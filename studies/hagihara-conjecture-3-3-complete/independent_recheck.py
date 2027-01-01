#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
independent_recheck.py -- blind, independent, exact re-verification of CLAIMS_SPEC.md (R1-R12).

Written from CLAIMS_SPEC.md alone (no other file of the project was read).  Only int and
fractions.Fraction arithmetic is used; no floats, no '/' operator (all rational divisions go
through fdiv / Fraction(num, den) or symbolic helpers).  Every claimed result transcribed from
CLAIMS_SPEC.md lives in the literal tables below (R*_CLAIMS / R*_DEFS / WITNESS_*), written as
small Python-syntax expression strings that are parsed by a private AST evaluator into exact
(Laurent-)polynomials, rational functions or truncated power series, and then compared with the
independently computed objects for exact equality.

Interpretations of ambiguous points (also listed in the final report):
  * R5: the recurrence behind the cube-root matrix is Delta^3 g = B Delta g + A g (as in R4).
  * R6: the (II-1) relations a = (1+s)/3, p0 = (s^2-1)/3 (i.e. 3a^2-2a-p0 = 0) of R2 are in force;
        without them k + beta1 = (a+p0+p1)/a^2 is not an identity.
  * R4: (1+9p2)^(3/2) with s = 1+9p2 = 3t^2, t >= 0, is the principal power (sqrt(3) t)^3.
  * R8/R9 "O(eps^m)" means: all coefficients of eps^0..eps^(m-1) of (entry - stated leading
        part) vanish identically as Laurent polynomials in the symbols.  Truncations are deep
        enough (eps^6 resp. eps^10) that every checked coefficient is exact.
  * R10: "slow exponent = real part of the eigenvalues of M_s" is taken as trace(M_s)/2 (the
        common real part of a complex-conjugate pair); in the sqrt(n) regime the slow exponent
        is (eps^2-coefficient of det Z)/2, i.e. log-modulus rate of the complex pair of Z
        (eps^2 = 1/n).  Fast exponents: eps (resp. eps^2) coefficient of |N22|*(1+1/n)^m.
        gap = slow - fast.
  * R12: N = {0,1,2,...}.  "Q <=_d"-type comparisons follow the definition in R12; the strict
        "P <_2 U" of the hypothesis is read as: leading term of U - P among exponents > -2
        exists and is positive.  The hypothesis rule is cross-checked against this definition
        on a grid.  d of each case must equal 1 - (lowest x-exponent present in R_P).
  * W14 "Q-R_P = O(x^-4)" is checked as the exact (sharp) leading exponent -4 of Q - R_P
        (true: the x^-4 coefficient is q4 = -2/3 != 0); "C+2t^3 = 0" uses t = sqrt(s/3) = 1.
  * W12 "Q -> -inf": verdict fails with leading exponent e >= 1 of Q - R_P and Q's own leading
        coefficient negative.  The listed bound Q <= -5 (n >= 4) is also checked to be attained
        at n = 4; the listed |P| <= 1 bound is the Lemma Q-infinity bound P <= 1 (same constant)
        and Q <= -3 is the Lemma bound -L* with L* = 3 from R11.
  * PIN_LAURENT (bottom of the tables) is NOT a claim of the spec: it is a redundant hand/derived
    transcription of the Laurent coefficients (top exponent .. x^-4) of the spec's P and Q, used
    only so that any change of a witness definition is detected.
"""
import sys
import ast
from fractions import Fraction

# =====================================================================================
#                CLAIM / DEFINITION TABLES TRANSCRIBED FROM CLAIMS_SPEC.md
# =====================================================================================

# --- shared finite differences (R2 line: dg = g1-g0, d2g = g2-2g1+g0, d3g = g3-3g2+3g1-g0)
DIFF_DEFS = {
    "dg": "g1 - g0",
    "d2g": "g2 - 2*g1 + g0",
    "d3g": "g3 - 3*g2 + 3*g1 - g0",
}

# --- R1
R1_CLAIMS = {
    "f3": "f2 + P*f1 + Q*f0",
    "g_base": "3",
    "B": "9*P + 3",
    "A": "9*P + 27*Q + 2",
    "lhs": "g3 - 3*g2 + 3*g1 - g0",
    "rhs": "B*(g1 - g0) + A*g0",
}

# --- R2
R2_CLAIMS = {
    "a": "(1+s)/3",
    "p0": "(s**2-1)/3",
    "r0": "a**3 - a**2 - p0*a",
    "k": "3 - 1/a",
    "beta": "(P - p0)/a**2",
    "alpha": "((P - p0)*a + Q - r0)/a**3",
    "rhs": "-k*d2g + beta*dg + alpha*g0",
    "zero1": "3*a**2 - 2*a - p0",
    "eq_3a1": ("3*a - 1", "s"),
    "eq_k": ("k", "(3*a-1)/a"),
    "eq_r0": ("r0", "-(1+s)**2*(2*s-1)/27"),
    "eq_r0p03": ("r0 + p0**3", "(1+s)**2*s**3*(s-2)/27"),
}

# --- R3
R3_CLAIMS = {
    "rec": "-k*d2g + beta*dg + alpha*g",
    "u": "g + dg/k",
    "v": "dg + d2g/k",
    "phi": "d2g",
    "L": "beta*dg + alpha*g",
    "u_next": "u + v",
    "v_next": "v + L/k",
    "phi_next": "(1-k)*phi + L",
    "dg_back": "v - phi/k",
    "g_back": "u - v/k + phi/k**2",
}

# --- R4
R4_CLAIMS = {
    "rec": "B*dg + A*g",
    "X": ["g", "n*dg", "n**2*d2g"],
    "T": [["1", "1/n", "0"],
          ["0", "1+1/n", "(n+1)/n**2"],
          ["(n+1)**2*A", "(n+1)**2*B/n", "(1+1/n)**2"]],
    "B_asym": "9*p2/n**2 + rb/n**3",
    "A_asym": "alpha3/n**3 + ra/n**4",
    "M": [["0", "1", "0"], ["0", "1", "1"], ["alpha3", "9*p2", "2"]],
    "Phi": "gam*(gam-1)*(gam-2) - 9*p2*gam - alpha3",
    "Phi_shift": "tau**3 - s*tau - C",
    "s": "1 + 9*p2",
    "C": "9*p2 + alpha3",
    "P_asym": "-1/3 + p2/x**2 + p3/x**3 + rp/x**4",
    "Q_asym": "1/27 - p2/(3*x**2) + q3/x**3 + rq/x**4",
    "alpha3": "9*p3 + 27*q3",
    "hag_rat": "(p2+p3)/3",
    "hag_coef": "2/(81*r3)",
    "hag_base": "1+9*p2",
    "hag_exp": "3/2",
    "s_param": "3*t**2",
    "p2_of_t": "(3*t**2-1)/9",
    "c_t": "(p2+p3)/3 + 2*t**3/27",
    "id_lhs": "27*(q3 + c)",
    "id_rhs": "C + 2*t**3",
    "split_lhs": "tau**3 - 3*t**2*tau + 2*t**3",
    "split_rhs": "(tau-t)**2*(tau+2*t)",
    "Phi_split": "(tau-t)**2*(tau+2*t) - (C + 2*t**3)",
    "eigvec": ["1", "gam", "gam*(gam-1)"],
    "eig_res": ["0", "0", "-Phi"],
}

# --- R5
R5_CLAIMS = {
    "X": ["g", "dg/h", "d2g/h**2"],
    "sigma": "h/h1",
    "T": [["1", "h", "0"],
          ["0", "sigma", "sigma*h"],
          ["sigma**2*A/h**2", "sigma**2*B/h", "sigma**2"]],
    "M0": [["0", "1", "0"], ["0", "0", "1"], ["-1", "0", "0"]],
    "M0_char": "mu**3 + 1",
    "M0_eigvec": ["1", "mu", "mu**2"],
    "M0_eig_res": ["0", "0", "-(mu**3+1)"],
    "re_omega": "1/2",
    "im_omega_sq": "3/4",
    "abs_sq": "1 + h + h**2",
    "diff1": ("(1-h)**2", "3*h"),
    "diff2": ("(1+h/2)**2", "3*h**2/4"),
}

# --- R6
R6_CLAIMS = {
    "beta1": "p1/a**2",
    "alpha2": "(p2*a + q2)/a**3",
    "b": "p2*a + (a+p0+p1)**2/(4*(3*a-1))",
    "kb": ("k + beta1", "(a + p0 + p1)/a**2"),
    "disc": ("(k + beta1)**2 + 4*k*alpha2", "4*(3*a-1)*(q2 + b)/a**4"),
    "Ms": [["0", "1"], ["alpha2/k", "1 + beta1/k"]],
    "Ms_char": "gam**2 - (1 + beta1/k)*gam - alpha2/k",
}

# --- R7
R7_CLAIMS = {
    "chi": "Z**3 - Z**2 - p0*Z - q0",
    "vieta1": "z + 2*u - 1",
    "vieta2": "2*u*z + u**2 + v**2 + p0",
    "vieta3": "z*(u**2 + v**2) - q0",
    "u_from_v1": "(1 - z)/2",
    "uv_from_v2": "-p0 - 2*u*z",
    "lhs": "u**2 + v**2 - z**2",
    "rhs": "-p0 - z",
    "chi_at": "-p0**3 - q0",
}

# --- R8
R8_SETUP = {"a_eps_step": 1, "a_j0": 2, "b_eps_step": 2, "b_j0": 1}
R8_DEFS = {
    "nu": "alpha/k",
    "zeta": "-beta/k**2 + alpha/k**3",
    "mu": "zeta/k",
    "G": [["1", "1", "0"],
          ["alpha/k", "1 + (beta - alpha/k)/k", "(-beta/k + alpha/k**2)/k"],
          ["alpha", "beta - alpha/k", "1 - k - beta/k + alpha/k**2"]],
    "R": [["1", "0", "0"], ["0", "1", "-mu"], ["nu", "0", "1"]],
    "Rinv_next": [["1", "0", "0"], ["-mu1*nu1", "1", "mu1"], ["-nu1", "0", "1"]],
}
R8_EXACT = {"N00": "1", "N01": "1"}
R8A_CLAIMS = {
    "N02": ("b1/k**3*e", 2),
    "N12": ("0", 2),
    "N20": ("0", 3),
    "N21": ("b1*e", 2),
    "N10": ("a2/k*e**2", 3),
    "N11": ("1 + b1/k*e", 2),
    "N22": ("1 - k - b1/k*e", 2),
}
R8B_CLAIMS = {
    "N02": ("0", 2),
    "N12": ("0", 4),
    "N20": ("0", 4),
    "N21": ("0", 2),
    "N10": ("a1/k*e**2", 4),
    "N11": ("1 + (b1/k - a1/k**2)*e**2", 4),
    "N22": ("1 - k + (a1/k**2 - b1/k)*e**2", 4),
}

# --- R9
R9_DEFS = {
    "a1": "-k*eta**2",
    "w_exp": "-1/2",
    "h": "eta*e",
    "h1": "eta*e*w",
    "S": [["N00", "N01*h"], ["N10/h1", "N11*h/h1"]],
    "c": "1/2 + b1/k + eta**2/k",
    "kp": "-c*e/(4*eta)",
    "kpp": "kp*w",
    "K_unit": [["0", "1"], ["1", "0"]],
}
R9_CLAIMS = {
    "Z": [["1 + c/2*e**2", "eta*e"], ["-eta*e", "1 + c/2*e**2"]],
    "O": 3,
}

# --- R10
R10_CLAIMS = {
    "a": "1",
    "k_at_a": "2",
    "b1_at_a": "p1",
    "euler_m": "1/2",
    "euler_slow_def": "(k+beta1)/(2*k)",
    "euler_slow": "(2+p1)/4",
    "euler_fast": "p1/2 + 1/2",
    "euler_gap": "-p1/4",
    "sqrt_m": "1/4",
    "sqrt_slow_def": "c/2 + eta**2/2",
    "sqrt_slow": "1/4 + p1/4 + 3*kappa/8",
    "sqrt_fast": "p1/2 + kappa/4 + 1/4",
    "sqrt_gap": "-p1/4 + kappa/8",
    "kappa": "2*eta**2",
}

# --- R11
R11_CLAIMS = {
    "F3": "F2 + F1 - L*F0",
    "F4": "F3 + F2 - L*F1",
    "F5": "F4 + F3 - L*F2",
    "F5_closed": "-(L-3)*F2 - (L-2)*F1 - 2*L*F0",
    "L_star": "3",
    "F5_at_star": "-F1 - 6*F0",
}

# --- R12: Hagihara threshold, rules, hypothesis
R12_RULES = {
    "p0_crit": "-1/3",
    "II1_s_sq": "1 + 3*p0",
    "II1_a": "(1+s)/3",
    "II1_b": "p2*a + (a+p0+p1)**2/(4*s)",
    "II1_RP": "(a**3 - a**2 - p0*a) - p1*a/x - b/x**2",
    "II1_d": 3,
    "II2_RP": "1/27 - p1/(3*x)",
    "II2_d": 2,
    "II3_RP": "1/27 - p2/(3*x**2) - c/x**3",
    "II3_d": 4,
    "t_sq": "s/3",
    "rule_lhs": "C + 2*t**3",
    "rule_cmp_l": "27*C**2",
    "rule_cmp_r": "4*s**3",
    "hyp_lower": "-1/3 - 1/(9*x**2)",
    "hyp_lower_d": 3,
    "hyp_upper": "1 - 2/x",
    "hyp_upper_d": 2,
    "hyp_p0_lo": "-1/3",
    "hyp_p0_hi": "1",
    "hyp_p1_hi": "-2",
    "hyp_p2_lo": "-1/9",
}
R12_FORMULAS = {
    "alpha1": "(p1*a + q1)/a**3",
    "kappa": "-alpha1",
    "q2+b": "q2 + b",
    "disc43": "4*s**3 - 27*C**2",
}

WITNESS_ORDER = ["W1", "W1c", "W2", "W2c", "W3", "W4", "W5", "W6", "W7", "W8", "W9", "W10",
                 "W11", "W12", "W13", "W14"]
WITNESS_DEFS = {
    "W1": ("-1/3 + 1/(9*(x+1)**2)", "1/27 - 1/(27*(x+1)**2) - 1/(9*(x+1)**3)"),
    "W1c": ("-1/3 + 1/(9*(x+1)**2)", "1/27 - 1/(27*(x+1)**2) + 1/(9*(x+1)**3)"),
    "W2": ("-1/3 - 1/(9*(x+1)**2)", "1/27 + 1/(27*(x+1)**2)"),
    "W2c": ("-1/3 - 1/(9*(x+1)**2)", "1/27 + 1/(27*(x+1)**2) + 2/(27*(x+1)**3)"),
    "W3": ("-1/3 - 1/(18*(x+1)**2)", "1/27 + 1/(54*(x+1)**2)"),
    "W4": ("-1/3 - 1/(18*(x+1)**2)", "1/27 - 1/(54*(x+1)**2)"),
    "W5": ("-1/3 - 1/(18*(x+1)**2)", "1/27 - 1/(54*(x+1))"),
    "W6": ("-1/3 - 1/(18*(x+1)**2)", "1/54"),
    "W7": ("-5/16", "25/864 - 1/(64*(x+1)**2)"),
    "W8": ("1/(x+1)", "-4/27 - 1/(x+1)"),
    "W9": ("1 - 3/(x+1)", "-1 + 3/(x+1) - 1/(x+1)**2"),
    "W10": ("1 - 3/(x+1)", "-1 + 5/(2*(x+1))"),
    "W11": ("(2-x)/(3*x+3)", "(2*x-53)/(54*x+27)"),
    "W12": ("-1/3", "-x-1"),
    "W13": ("1 - 3/(x+1)", "-2"),
    "W14": ("-1/3 + 2/(9*(x+3)**2)", "1/27 - 2/(27*(x+3)**2) - 4/(27*(x+3)**3)"),
}
# rows stating "same P" / "as W3"
WITNESS_SAME_P = {"W1c": "W1", "W2c": "W2", "W4": "W3", "W5": "W3", "W6": "W3", "W10": "W9"}

WITNESS_CLAIMS = {
    "W1": {"hyp": True, "case": "II-3", "verdict": "fails", "order": -3,
           "p2": "1/9", "p3": "-2/9", "q2": "-1/27", "q3": "-1/27", "s": "2", "alpha3": "-3",
           "C": "-2", "disc43": "-76", "Phi": "gam**3 - 3*gam**2 + gam + 3"},
    "W1c": {"hyp": True, "case": "II-3", "verdict": "holds",
            "q3": "5/27", "alpha3": "3", "C": "4"},
    "W2": {"hyp": True, "case": "II-3", "p2": "-1/9", "verdict": "fails", "order": -3,
           "p3": "2/9", "q3": "-2/27", "s": "0", "alpha3": "0", "C": "-1",
           "Phi": "(gam-1)**3 + 1"},
    "W2c": {"hyp": True, "case": "II-3", "verdict": "holds", "C": "1"},
    "W3": {"hyp": True, "case": "II-3", "p2": "-1/18", "verdict": "fails", "order": -3,
           "p3": "1/9", "q3": "-1/27", "s": "1/2", "alpha3": "0", "C": "-1/2",
           "disc43": "-25/4"},
    "W4": {"hyp": True, "case": "II-3", "verdict": "fails", "order": -2,
           "QmR_lead": ("-1/27", -2), "A_lead": ("-1", -2), "B_lead": ("-1/2", -2)},
    "W5": {"hyp": True, "case": "II-3", "verdict": "fails", "order": -1,
           "A_lead": ("-1/2", -1)},
    "W6": {"hyp": True, "case": "II-3", "verdict": "fails", "order": 0,
           "q0": "1/54", "r0": "1/27", "q0_lt_r0": True,
           "chi_arg": "1/3", "chi_val": "1/54", "chi_pos": True},
    "W7": {"hyp": True, "case": "II-1", "s": "1/4", "verdict": "fails", "order": -2,
           "a": "5/12", "k": "3/5", "r0": "25/864", "b": "25/2304", "q2": "-1/64",
           "q2+b": "-11/2304", "alpha2": "-27/125", "disc": "-99/625"},
    "W8": {"hyp": True, "case": "II-1", "s": "1", "verdict": "fails", "order": -1,
           "a": "2/3", "k": "3/2", "r0": "-4/27", "p1": "1", "q1": "-1", "alpha1": "-9/8"},
    "W9": {"hyp": True, "case": "II-1", "s": "2", "p0": "1", "verdict": "fails", "order": -2,
           "p1": "-3", "p2": "3", "q1": "3", "q2": "-4", "b": "25/8", "q2+b": "-7/8",
           "alpha2": "-1", "disc": "-7", "gap_formula": "-p1/4", "gap": "3/4"},
    "W10": {"hyp": True, "case": "II-1", "s": "2", "verdict": "fails", "order": -1,
            "q1": "5/2", "alpha1": "-1/2", "kappa": "1/2",
            "gap_formula": "-p1/4 + kappa/8", "gap": "13/16"},
    "W11": {"hyp": True, "case": "II-2", "verdict": "fails", "order": -1, "p1": "1",
            "QmR_lead": ("-2/3", -1), "A_lead": ("-18", -1), "B_lead": ("9", -1)},
    "W12": {"hyp": True, "case": "II-3", "verdict": "fails", "Q_to_minus_inf": True,
            "bound_n0": "4", "Q_le": "-5", "absP_le": "1", "P_le_lemma": "1",
            "Q_le_lemma": "-3"},
    "W13": {"hyp": True, "case": "II-1", "verdict": "fails", "order": 0,
            "q0": "-2", "r0": "-1", "q0_lt_r0": True,
            "chi_arg": "-1", "chi_val": "1", "chi_pos": True},
    "W14": {"hyp": True, "case": "II-3", "verdict": "holds",
            "p2": "2/9", "p3": "-4/3", "q2": "-2/27", "q3": "8/27", "s": "3", "t": "1",
            "alpha3": "-4", "C": "-2", "C+2t3": "0", "c": "-8/27", "q3+c": "0",
            "QmR_O": -4, "Phi": "gam**3 - 3*gam**2 + 4",
            "Phi_factored": "(gam+1)*(gam-2)**2"},
}

# Redundant transcription (NOT a spec claim): Laurent coefficients of the spec's P and Q at
# x = infinity, from the top exponent down to x^-4:  (top_exponent, [coefficients]).
PIN_LAURENT = {
    "W1": ((0, ["-1/3", "0", "1/9", "-2/9", "1/3"]),
           (0, ["1/27", "0", "-1/27", "-1/27", "2/9"])),
    "W1c": ((0, ["-1/3", "0", "1/9", "-2/9", "1/3"]),
            (0, ["1/27", "0", "-1/27", "5/27", "-4/9"])),
    "W2": ((0, ["-1/3", "0", "-1/9", "2/9", "-1/3"]),
           (0, ["1/27", "0", "1/27", "-2/27", "1/9"])),
    "W2c": ((0, ["-1/3", "0", "-1/9", "2/9", "-1/3"]),
            (0, ["1/27", "0", "1/27", "0", "-1/9"])),
    "W3": ((0, ["-1/3", "0", "-1/18", "1/9", "-1/6"]),
           (0, ["1/27", "0", "1/54", "-1/27", "1/18"])),
    "W4": ((0, ["-1/3", "0", "-1/18", "1/9", "-1/6"]),
           (0, ["1/27", "0", "-1/54", "1/27", "-1/18"])),
    "W5": ((0, ["-1/3", "0", "-1/18", "1/9", "-1/6"]),
           (0, ["1/27", "-1/54", "1/54", "-1/54", "1/54"])),
    "W6": ((0, ["-1/3", "0", "-1/18", "1/9", "-1/6"]),
           (0, ["1/54", "0", "0", "0", "0"])),
    "W7": ((0, ["-5/16", "0", "0", "0", "0"]),
           (0, ["25/864", "0", "-1/64", "1/32", "-3/64"])),
    "W8": ((-1, ["1", "-1", "1", "-1"]),
           (0, ["-4/27", "-1", "1", "-1", "1"])),
    "W9": ((0, ["1", "-3", "3", "-3", "3"]),
           (0, ["-1", "3", "-4", "5", "-6"])),
    "W10": ((0, ["1", "-3", "3", "-3", "3"]),
            (0, ["-1", "5/2", "-5/2", "5/2", "-5/2"])),
    "W11": ((0, ["-1/3", "1", "-1", "1", "-1"]),
            (0, ["1/27", "-1", "1/2", "-1/4", "1/8"])),
    "W12": ((0, ["-1/3", "0", "0", "0", "0"]),
            (1, ["-1", "-1", "0", "0", "0", "0"])),
    "W13": ((0, ["1", "-3", "3", "-3", "3"]),
            (0, ["-2", "0", "0", "0", "0"])),
    "W14": ((0, ["-1/3", "0", "2/9", "-4/3", "6"]),
            (0, ["1/27", "0", "-2/27", "8/27", "-2/3"])),
}

# ----------------------------- configuration (not claims) ----------------------------
CONFIG_T_A = 6        # keep eps^0..eps^6 in R8(a)
CONFIG_T_B = 10       # keep eps^0..eps^10 in R8(b)/R9
CONFIG_LAURENT_K = 6  # Laurent expansions at infinity down to x^-6
CONFIG_GRID_P0 = ["-1", "-1/2", "-1/3", "-1/4", "0", "1/2", "1", "5/4", "3/2", "2"]
CONFIG_GRID_P1 = ["-4", "-3", "-5/2", "-2", "-3/2", "-1", "0", "1/2", "1"]
CONFIG_GRID_P2 = ["-1", "-1/8", "-1/9", "-1/10", "-1/18", "0", "1"]
CONFIG_GRID_P3 = ["-1", "0", "1"]

FINAL_LINE = ("INDEPENDENT RECHECK: ALL 11 IDENTITY CLAIMS (R1-R11) AND 16 WITNESSES (R12) "
              "VERIFIED")

# =====================================================================================
#                                   infrastructure
# =====================================================================================


class CheckFailure(Exception):
    pass


def need(cond, msg):
    if not cond:
        raise CheckFailure(msg)


ALLOWED_IMPORTS = ("sys", "ast", "fractions", "re")
FORBIDDEN_NAMES = ("float", "eval", "exec", "compile", "__import__", "complex")


def self_audit():
    with open(__file__, encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            need(type(node.value).__name__ not in ("float", "complex"),
                 "self-audit: float/complex literal at line " + str(node.lineno))
        if isinstance(node, ast.BinOp):
            need(not isinstance(node.op, ast.Div), "self-audit: '/' at line " + str(node.lineno))
        if isinstance(node, ast.AugAssign):
            need(not isinstance(node.op, ast.Div), "self-audit: '/=' at line " + str(node.lineno))
        need(not isinstance(node, ast.Assert), "self-audit: assert statement")
        if isinstance(node, ast.Dict):
            seen = []
            for kn in node.keys:
                if isinstance(kn, ast.Constant):
                    need(kn.value not in seen,
                         "self-audit: duplicate dict key " + repr(kn.value) + " at line " +
                         str(kn.lineno))
                    seen.append(kn.value)
        if isinstance(node, ast.Name):
            need(node.id not in FORBIDDEN_NAMES, "self-audit: forbidden name " + node.id)
        if isinstance(node, ast.Attribute):
            need(node.attr not in FORBIDDEN_NAMES, "self-audit: forbidden attribute " + node.attr)
        if isinstance(node, ast.Import):
            for al in node.names:
                need(al.name in ALLOWED_IMPORTS, "self-audit: import " + al.name)
        if isinstance(node, ast.ImportFrom):
            need(node.level == 0 and node.module in ALLOWED_IMPORTS,
                 "self-audit: from-import " + str(node.module))


def fdiv(a, b):
    a = Fraction(a)
    b = Fraction(b)
    need(b != 0, "division by zero")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def sgn(q):
    if q > 0:
        return 1
    if q < 0:
        return -1
    return 0


def igcd(a, b):
    a, b = abs(a), abs(b)
    while b:
        a, b = b, a % b
    return a


def isqrt_int(n):
    need(n >= 0, "isqrt of negative")
    if n < 2:
        return n
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def rat_sqrt(q):
    q = Fraction(q)
    if q < 0:
        return None
    a, b = q.numerator, q.denominator
    ra, rb = isqrt_int(a), isqrt_int(b)
    if ra * ra == a and rb * rb == b:
        return Fraction(ra, rb)
    return None


# ------------------------------ Laurent polynomials ---------------------------------
_MM = {}


def mono_mul(m1, m2):
    key = (m1, m2)
    r = _MM.get(key)
    if r is None:
        if not m1:
            r = m2
        elif not m2:
            r = m1
        else:
            d = dict(m1)
            for v, e in m2:
                d[v] = d.get(v, 0) + e
            r = tuple(sorted((v, e) for v, e in d.items() if e != 0))
        _MM[key] = r
    return r


def lift(o):
    if isinstance(o, LP):
        return o
    if isinstance(o, (int, Fraction)) and not isinstance(o, bool):
        return LP.const(o)
    raise CheckFailure("internal: cannot lift operand to LP")


def mul_into(d, a, b):
    for m1, c1 in a.t.items():
        for m2, c2 in b.t.items():
            m = mono_mul(m1, m2)
            d[m] = d.get(m, 0) + c1 * c2


class LP:
    """Laurent polynomial in named symbols with Fraction coefficients."""
    __slots__ = ("t",)

    def __init__(self, t=None):
        self.t = {} if t is None else t

    @staticmethod
    def const(c):
        c = Fraction(c)
        return LP({(): c}) if c != 0 else LP()

    @staticmethod
    def var(name, e=1):
        return LP({((name, e),): Fraction(1)})

    def is_zero(self):
        return not self.t

    def __add__(self, o):
        o = lift(o)
        d = dict(self.t)
        for m, c in o.t.items():
            v = d.get(m, 0) + c
            if v == 0:
                d.pop(m, None)
            else:
                d[m] = v
        return LP(d)

    __radd__ = __add__

    def __neg__(self):
        return LP({m: -c for m, c in self.t.items()})

    def __sub__(self, o):
        return self + (-lift(o))

    def __rsub__(self, o):
        return lift(o) + (-self)

    def __mul__(self, o):
        o = lift(o)
        d = {}
        mul_into(d, self, o)
        return LP({m: c for m, c in d.items() if c != 0})

    __rmul__ = __mul__

    def inv(self):
        need(len(self.t) == 1, "internal: inverse of non-monomial Laurent polynomial")
        (m, c), = self.t.items()
        return LP({tuple((v, -e) for v, e in m): fdiv(1, c)})

    def __pow__(self, e):
        need(isinstance(e, int), "internal: non-integer power")
        if e < 0:
            return self.inv() ** (-e)
        r = LP.const(1)
        b = self
        while e:
            if e & 1:
                r = r * b
            b = b * b
            e >>= 1
        return r

    def eq(self, o):
        return (self - lift(o)).is_zero()

    def const_value(self):
        if not self.t:
            return Fraction(0)
        if len(self.t) == 1 and () in self.t:
            return self.t[()]
        return None

    def exps(self, name):
        out = []
        for m in self.t:
            e = 0
            for v, ex in m:
                if v == name:
                    e = ex
            out.append(e)
        return out

    def coeff(self, name, e):
        d = {}
        for m, c in self.t.items():
            ee = 0
            rest = []
            for v, ex in m:
                if v == name:
                    ee = ex
                else:
                    rest.append((v, ex))
            if ee == e:
                key = tuple(rest)
                d[key] = d.get(key, 0) + c
        return LP({m: c for m, c in d.items() if c != 0})

    def subst(self, name, val):
        val = lift(val)
        res = LP()
        cache = {}
        for m, c in self.t.items():
            ee = 0
            rest = []
            for v, ex in m:
                if v == name:
                    ee = ex
                else:
                    rest.append((v, ex))
            term = LP({tuple(rest): c})
            if ee != 0:
                if ee not in cache:
                    cache[ee] = val ** ee
                term = term * cache[ee]
            res = res + term
        return res

    def reduce_square(self, name, sq):
        """Replace name**2 by sq (name**e -> sq**(e//2) * name**(e%2))."""
        sq = lift(sq)
        res = LP()
        for m, c in self.t.items():
            ee = 0
            rest = []
            for v, ex in m:
                if v == name:
                    ee = ex
                else:
                    rest.append((v, ex))
            q, r = divmod(ee, 2)
            term = LP({tuple(rest): c}) * (sq ** q)
            if r:
                term = term * LP.var(name, r)
            res = res + term
        return res


# ------------------------------ rational functions ----------------------------------
def rlift(o):
    if isinstance(o, Rat):
        return o
    return Rat(lift(o))


class Rat:
    """Quotient of two Laurent polynomials; monomial denominators are absorbed."""
    __slots__ = ("n", "d")

    def __init__(self, n, d=None):
        n = lift(n)
        d = LP.const(1) if d is None else lift(d)
        need(not d.is_zero(), "zero denominator")
        if len(d.t) == 1:
            n = n * d.inv()
            d = LP.const(1)
        self.n = n
        self.d = d

    def __add__(self, o):
        o = rlift(o)
        if (self.d - o.d).is_zero():
            return Rat(self.n + o.n, self.d)
        return Rat(self.n * o.d + o.n * self.d, self.d * o.d)

    __radd__ = __add__

    def __neg__(self):
        return Rat(-self.n, self.d)

    def __sub__(self, o):
        return self + (-rlift(o))

    def __rsub__(self, o):
        return rlift(o) + (-self)

    def __mul__(self, o):
        o = rlift(o)
        return Rat(self.n * o.n, self.d * o.d)

    __rmul__ = __mul__

    def is_zero(self):
        return self.n.is_zero()

    def eq(self, o):
        return (self - rlift(o)).is_zero()

    def to_lp(self):
        need(len(self.d.t) == 1, "expected a Laurent polynomial, got a proper rational function")
        return self.n * self.d.inv()

    def const_value(self):
        v = self.to_lp().const_value()
        need(v is not None, "expected a rational constant")
        return v


def rdiv(a, b):
    a = rlift(a)
    b = rlift(b)
    need(not b.is_zero(), "division by zero rational function")
    return a * Rat(b.d, b.n)


# ------------------------------ truncated power series ------------------------------
def slift(o, T):
    if isinstance(o, Ser):
        return o
    return Ser([lift(o)], T)


class Ser:
    """Power series in eps truncated after eps^T, coefficients LP."""
    __slots__ = ("c", "T")

    def __init__(self, c, T):
        c = list(c[:T + 1])
        while len(c) < T + 1:
            c.append(LP())
        self.c = c
        self.T = T

    def __add__(self, o):
        o = slift(o, self.T)
        T = min(self.T, o.T)
        return Ser([self.c[i] + o.c[i] for i in range(T + 1)], T)

    __radd__ = __add__

    def __neg__(self):
        return Ser([-x for x in self.c], self.T)

    def __sub__(self, o):
        return self + (-slift(o, self.T))

    def __rsub__(self, o):
        return slift(o, self.T) + (-self)

    def __mul__(self, o):
        o = slift(o, self.T)
        T = min(self.T, o.T)
        acc = [dict() for _ in range(T + 1)]
        for i in range(T + 1):
            a = self.c[i]
            if a.is_zero():
                continue
            for j in range(T + 1 - i):
                b = o.c[j]
                if b.is_zero():
                    continue
                mul_into(acc[i + j], a, b)
        return Ser([LP({m: v for m, v in d.items() if v != 0}) for d in acc], T)

    __rmul__ = __mul__

    def scale(self, x):
        x = lift(x)
        return Ser([y * x for y in self.c], self.T)

    def valuation(self):
        for i, x in enumerate(self.c):
            if not x.is_zero():
                return i
        return None

    def shift(self, m):
        for i in range(m):
            need(self.c[i].is_zero(), "series division: dividend has a pole")
        return Ser(self.c[m:], self.T - m)

    def inverse(self):
        c0 = self.c[0]
        need(len(c0.t) == 1, "series inverse: constant term not an invertible monomial")
        i0 = c0.inv()
        one = Ser([LP.const(1)], self.T)
        x = one - self.scale(i0)
        res = one
        pw = one
        for _ in range(self.T):
            pw = pw * x
            if pw.valuation() is None:
                break
            res = res + pw
        return res.scale(i0)

    def map(self, fn):
        return Ser([fn(x) for x in self.c], self.T)


def ser_div(a, b):
    a = slift(a, b.T)
    m = b.valuation()
    need(m is not None, "series division by zero")
    if m == 0 and len(b.c[0].t) == 1 and all(x.is_zero() for x in b.c[1:]):
        return a.scale(b.c[0].inv())
    return a.shift(m) * b.shift(m).inverse()


def binom_ser(r, x, T):
    """(1 + x)^r as a truncated series, x with zero constant term, r rational."""
    r = Fraction(r)
    x = slift(x, T)
    need(x.c[0].is_zero(), "binomial series needs zero constant term")
    res = Ser([LP.const(1)], T)
    term = Ser([LP.const(1)], T)
    coef = Fraction(1)
    for m in range(1, T + 1):
        term = term * x
        coef = fdiv(coef * (r - (m - 1)), m)
        if term.valuation() is None:
            break
        res = res + term.scale(LP.const(coef))
    return res


# ------------------------------ expression evaluator --------------------------------
class RatDom:
    def const(self, c):
        return Rat(LP.const(c))

    def div(self, a, b):
        return rdiv(a, b)

    def pow(self, a, e):
        if e < 0:
            return rdiv(Rat(LP.const(1)), self.pow(a, -e))
        r = Rat(LP.const(1))
        for _ in range(e):
            r = r * a
        return r


class SerDom:
    def __init__(self, T):
        self.T = T

    def const(self, c):
        return Ser([LP.const(c)], self.T)

    def div(self, a, b):
        return ser_div(slift(a, self.T), slift(b, self.T))

    def pow(self, a, e):
        if e < 0:
            return ser_div(self.const(1), self.pow(a, -e))
        r = self.const(1)
        for _ in range(e):
            r = r * a
        return r


RDOM = RatDom()


def _int_const(node):
    if isinstance(node, ast.Constant) and type(node.value).__name__ == "int":
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -_int_const(node.operand)
    raise CheckFailure("exponent must be an integer literal")


def _ev(node, env, dom):
    if isinstance(node, ast.Constant):
        need(type(node.value).__name__ == "int", "non-integer literal in expression")
        return dom.const(Fraction(node.value))
    if isinstance(node, ast.Name):
        need(node.id in env, "unknown symbol '" + node.id + "' in expression")
        return env[node.id]
    if isinstance(node, ast.UnaryOp):
        v = _ev(node.operand, env, dom)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return v
        raise CheckFailure("unsupported unary operator")
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Pow):
            return dom.pow(_ev(node.left, env, dom), _int_const(node.right))
        a = _ev(node.left, env, dom)
        b = _ev(node.right, env, dom)
        if isinstance(node.op, ast.Add):
            return a + b
        if isinstance(node.op, ast.Sub):
            return a - b
        if isinstance(node.op, ast.Mult):
            return a * b
        if isinstance(node.op, ast.Div):
            return dom.div(a, b)
        raise CheckFailure("unsupported binary operator")
    raise CheckFailure("unsupported expression syntax")


_PARSE = {}


def ev(src, env=None, dom=RDOM):
    if src not in _PARSE:
        _PARSE[src] = ast.parse(src, mode="eval").body
    return _ev(_PARSE[src], {} if env is None else env, dom)


def evm(mat, env, dom=RDOM):
    return [[ev(s, env, dom) for s in row] for row in mat]


def num(src, env=None):
    return ev(src, env).const_value()


def sym(name):
    return Rat(LP.var(name))


def cst(q):
    return Rat(LP.const(q))


def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(p):
            acc = A[i][0] * B[0][j]
            for k in range(1, m):
                acc = acc + A[i][k] * B[k][j]
            row.append(acc)
        out.append(row)
    return out


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def req(a, b, msg):
    need(rlift(a).eq(rlift(b)), msg)


# ------------------------------ univariate rational functions -----------------------
def ptrim(p):
    p = [Fraction(c) for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    n = max(len(a), len(b))
    return ptrim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pneg(a):
    return [-c for c in a]


def psub(a, b):
    return padd(a, pneg(b))


def pmul(a, b):
    if not a or not b:
        return []
    r = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return ptrim(r)


def pscale(a, c):
    return ptrim([x * c for x in a])


def pdivmod(a, b):
    b = ptrim(b)
    need(b, "polynomial division by zero")
    a = ptrim(a)
    q = [Fraction(0)] * max(0, len(a) - len(b) + 1)
    while a and len(a) >= len(b):
        sh = len(a) - len(b)
        f = fdiv(a[-1], b[-1])
        q[sh] = f
        for i, c in enumerate(b):
            a[i + sh] -= f * c
        a = ptrim(a)
    return ptrim(q), a


def pgcd(a, b):
    a = ptrim(a)
    b = ptrim(b)
    while b:
        a, b = b, pdivmod(a, b)[1]
    return pscale(a, fdiv(1, a[-1]))


def peval(p, x):
    r = 0
    for c in reversed(p):
        r = r * x + c
    return r


class UR:
    """Reduced univariate rational function num/den in x (den monic)."""
    __slots__ = ("num", "den")

    def __init__(self, num_, den_):
        nn = ptrim(num_)
        dd = ptrim(den_)
        need(dd, "zero denominator")
        if not nn:
            self.num = []
            self.den = [Fraction(1)]
            return
        g = pgcd(nn, dd)
        nn = pdivmod(nn, g)[0]
        dd = pdivmod(dd, g)[0]
        lc = dd[-1]
        self.num = pscale(nn, fdiv(1, lc))
        self.den = pscale(dd, fdiv(1, lc))

    def __add__(self, o):
        return UR(padd(pmul(self.num, o.den), pmul(o.num, self.den)), pmul(self.den, o.den))

    def __neg__(self):
        return UR(pneg(self.num), self.den)

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        return UR(pmul(self.num, o.num), pmul(self.den, o.den))

    def same(self, o):
        return self.num == o.num and self.den == o.den


def lp_to_dict(p, var):
    out = {}
    for m, c in p.t.items():
        e = 0
        for v, ex in m:
            need(v == var, "unexpected symbol " + v + " in univariate expression")
            e = ex
        out[e] = c
    return out


def rat_to_ur(r, var="x"):
    nd = lp_to_dict(r.n, var)
    dd = lp_to_dict(r.d, var)
    mn = min(list(nd) + list(dd) + [0])
    nl = [Fraction(0)] * ((max(nd) if nd else 0) - mn + 1)
    for e, c in nd.items():
        nl[e - mn] = c
    dl = [Fraction(0)] * (max(dd) - mn + 1)
    for e, c in dd.items():
        dl[e - mn] = c
    return UR(nl, dl)


def ur_to_rat(u, var="x"):
    def tolp(p):
        res = LP()
        for i, c in enumerate(p):
            if c != 0:
                res = res + LP({((var, i),) if i else (): c})
        return res
    return Rat(tolp(u.num), tolp(u.den))


def parse_ur(src):
    return rat_to_ur(ev(src, {"x": sym("x")}))


def ur_const(q):
    return UR([Fraction(q)], [Fraction(1)])


def laurent(R, K):
    """Exact Laurent expansion at x = infinity: (top exponent, {e: coeff}) down to x^-K."""
    if not R.num:
        return (None, {})
    top = (len(R.num) - 1) - (len(R.den) - 1)
    U = list(reversed(R.num))
    V = list(reversed(R.den))
    W = []
    for i in range(max(top + K + 1, 0)):
        acc = U[i] if i < len(U) else Fraction(0)
        for j in range(1, min(i, len(V) - 1) + 1):
            acc -= V[j] * W[i - j]
        W.append(fdiv(acc, V[0]))
    return (top, {top - i: W[i] for i in range(len(W))})


def lcoef(L, e, K):
    top, d = L
    if top is None or e > top:
        return Fraction(0)
    need(e >= -K, "Laurent coefficient beyond computed range")
    return d[e]


def lead_term(R):
    if not R.num:
        return None
    return (fdiv(R.num[-1], R.den[-1]), (len(R.num) - 1) - (len(R.den) - 1))


def lead_within(R, d):
    """First nonzero Laurent coefficient (coef, e) with e > -d, or None."""
    top, L = laurent(R, d + 2)
    if top is None:
        return None
    for e in range(top, -d, -1):
        c = L.get(e, Fraction(0))
        if c != 0:
            return (c, e)
    return None


def to_int_poly(p):
    L = 1
    for c in p:
        L = L * c.denominator // igcd(L, c.denominator)
    return [c.numerator * (L // c.denominator) for c in p]


def divisors(c):
    out = []
    i = 1
    while i * i <= c:
        if c % i == 0:
            out.append(i)
            if i * i != c:
                out.append(c // i)
        i += 1
    return sorted(out)


def nonneg_int_roots(p):
    """Rational-root theorem: all roots in {0,1,2,...} of a nonzero polynomial."""
    ip = to_int_poly(ptrim(p))
    need(ip, "zero polynomial has every root")
    t = 0
    while ip[t] == 0:
        t += 1
    roots = [0] if t > 0 else []
    for dv in divisors(abs(ip[t])):
        if peval(ip, dv) == 0:
            roots.append(dv)
    return roots


def taylor_shift(p, n0):
    res = []
    for c in reversed(p):
        res = padd(pmul(res, [Fraction(n0), Fraction(1)]), [c])
    return res


def prove_le(R, L, n0, msg):
    """Exact proof that R(x) <= L for every real x >= n0 (shifted-coefficient sign test)."""
    Dd = ur_const(L) - R
    nn = taylor_shift(Dd.num, n0)
    dd = taylor_shift(Dd.den, n0)
    need(all(c >= 0 for c in dd) and dd and dd[0] > 0, msg + " (denominator sign)")
    need(all(c >= 0 for c in nn), msg)


def sign_q_lam_t3(q, lam, r):
    """Exact sign of q + lam*t^3 where t = sqrt(r) >= 0, lam > 0 (rational interval bisection)."""
    need(lam > 0 and r >= 0, "internal: bad irrational sign request")
    rt = rat_sqrt(r)
    if rt is not None:
        return sgn(q + lam * rt * rt * rt)
    lo = Fraction(0)
    hi = r if r > 1 else Fraction(1)
    half = Fraction(1, 2)
    for _ in range(4000):
        if q + lam * lo * lo * lo > 0:
            return 1
        if q + lam * hi * hi * hi < 0:
            return -1
        mid = (lo + hi) * half
        if mid * mid < r:
            lo = mid
        else:
            hi = mid
    raise CheckFailure("irrational sign undetermined")


# =====================================================================================
#                                         R1
# =====================================================================================
def check_R1():
    C = R1_CLAIMS
    env = {n: sym(n) for n in ("f0", "f1", "f2", "P", "Q")}
    env["f3"] = ev(C["f3"], env)
    base = ev(C["g_base"])
    for j in range(4):
        env["g" + str(j)] = RDOM.pow(base, j) * env["f" + str(j)]
    env["B"] = ev(C["B"], env)
    env["A"] = ev(C["A"], env)
    req(ev(C["lhs"], env), ev(C["rhs"], env), "R1 identity g3-3g2+3g1-g0 = B(g1-g0)+A g0")
    return "triple-root g-form g3-3g2+3g1-g0 = B(g1-g0) + A g0 (symbolic polynomial identity)"


# =====================================================================================
#                                         R2
# =====================================================================================
def check_R2():
    C = R2_CLAIMS
    env = {n: sym(n) for n in ("s", "f0", "f1", "f2", "P", "Q")}
    env["a"] = ev(C["a"], env)
    env["p0"] = ev(C["p0"], env)
    env["r0"] = ev(C["r0"], env)
    env["k"] = ev(C["k"], env)
    env["beta"] = ev(C["beta"], env)
    env["alpha"] = ev(C["alpha"], env)
    env["f3"] = ev(R1_CLAIMS["f3"], env)
    for j in range(4):
        env["g" + str(j)] = rdiv(env["f" + str(j)], RDOM.pow(env["a"], j))
    for nm in ("dg", "d2g", "d3g"):
        env[nm] = ev(DIFF_DEFS[nm], env)
    req(env["d3g"], ev(C["rhs"], env), "R2 a-form identity")
    req(ev(C["zero1"], env), 0, "R2: 3a^2-2a-p0 = 0")
    for key in ("eq_3a1", "eq_k", "eq_r0", "eq_r0p03"):
        lhs, rhs = C[key]
        req(ev(lhs, env), ev(rhs, env), "R2: " + lhs + " = " + rhs)
    return ("double-root a-form D^3g = -k D^2g + beta Dg + alpha g and the 4 side identities "
            "(symbolic rational identities in s)")


# =====================================================================================
#                                         R3
# =====================================================================================
def check_R3():
    C = R3_CLAIMS
    base = {n: sym(n) for n in ("g0", "g1", "g2", "k", "beta", "alpha")}

    def diffs(env):
        e = dict(env)
        e["g"] = e["g0"]
        e["dg"] = ev(DIFF_DEFS["dg"], e)
        e["d2g"] = ev(DIFF_DEFS["d2g"], e)
        return e

    e0 = diffs(base)
    rhs = ev(C["rec"], e0)
    # solve D^3g = rhs for g3 (D^3g is linear in g3 with coefficient 1)
    t0 = dict(e0)
    t0["g3"] = cst(0)
    t1 = dict(e0)
    t1["g3"] = cst(1)
    d3_0 = ev(DIFF_DEFS["d3g"], t0)
    req(ev(DIFF_DEFS["d3g"], t1) - d3_0, 1, "R3 internal: D^3g not monic in g3")
    g3 = rhs - d3_0
    e0["g3"] = g3
    req(ev(DIFF_DEFS["d3g"], e0), rhs, "R3 internal: g3")
    e1 = diffs({"g0": e0["g1"], "g1": e0["g2"], "g2": g3, "k": e0["k"], "beta": e0["beta"],
                "alpha": e0["alpha"]})
    for e in (e0, e1):
        for nm in ("u", "v", "phi", "L"):
            e[nm] = ev(C[nm], e)
    req(e1["u"], ev(C["u_next"], e0), "R3: u(n+1) = u + v")
    req(e1["v"], ev(C["v_next"], e0), "R3: v(n+1) = v + L/k")
    req(e1["phi"], ev(C["phi_next"], e0), "R3: phi(n+1) = (1-k)phi + L")
    req(e0["dg"], ev(C["dg_back"], e0), "R3: Dg = v - phi/k")
    req(e0["g"], ev(C["g_back"], e0), "R3: g = u - v/k + phi/k^2")
    return "(u,v,phi) system: 3 update identities + 2 inversion identities (symbolic, k invertible)"


# =====================================================================================
#                                         R4
# =====================================================================================
def check_R4():
    C = R4_CLAIMS
    # exact matrix
    env = {nm: sym(nm) for nm in ("g", "dg", "d2g", "A", "B", "n")}
    d3g = ev(C["rec"], env)
    Xn = [ev(s, env) for s in C["X"]]
    env1 = dict(env)
    env1["n"] = env["n"] + 1
    env1["g"] = env["g"] + env["dg"]
    env1["dg"] = env["dg"] + env["d2g"]
    env1["d2g"] = env["d2g"] + d3g
    Xn1 = [ev(s, env1) for s in C["X"]]
    T = evm(C["T"], env)
    TX = matmul(T, [[x] for x in Xn])
    for i in range(3):
        req(TX[i][0], Xn1[i], "R4: X(n+1) = T X(n), row " + str(i))
    # asymptotics: T = I + M/n + O(n^-2)
    envA = {nm: sym(nm) for nm in ("n", "p2", "alpha3", "ra", "rb")}
    envA["A"] = ev(C["A_asym"], envA)
    envA["B"] = ev(C["B_asym"], envA)
    TA = evm(C["T"], envA)
    M = evm(C["M"], envA)
    seen_rem = []
    for i in range(3):
        for j in range(3):
            E = TA[i][j] - (cst(1) if i == j else cst(0)) - rdiv(M[i][j], envA["n"])
            El = E.to_lp()
            need(all(e <= -2 for e in El.exps("n")),
                 "R4: T[%d][%d] != I + M/n + O(n^-2)" % (i, j))
            for mono in El.coeff("n", -2).t:
                seen_rem.extend(v for v, _ in mono)
    # the stated remainder orders O(n^-3) of B and O(n^-4) of A are exactly those that first
    # enter at the O(n^-2) level (so they are the weakest hypotheses giving the claim)
    need("ra" in seen_rem and "rb" in seen_rem, "R4: remainder orders of A, B not sharp")
    # characteristic polynomial and shift
    envP = {nm: sym(nm) for nm in ("gam", "p2", "alpha3", "tau")}
    MP = evm(C["M"], envP)
    gI = [[envP["gam"] if i == j else cst(0) for j in range(3)] for i in range(3)]
    Dm = det3([[gI[i][j] - MP[i][j] for j in range(3)] for i in range(3)])
    Phi = ev(C["Phi"], envP)
    req(Dm, Phi, "R4: det(gam I - M) = Phi(gam)")
    envP["s"] = ev(C["s"], envP)
    envP["C"] = ev(C["C"], envP)
    envS = dict(envP)
    envS["gam"] = 1 + envP["tau"]
    req(ev(C["Phi"], envS), ev(C["Phi_shift"], envP), "R4: Phi(1+tau) = tau^3 - s tau - C")
    # eigenvector
    envP["Phi"] = Phi
    v = [ev(s, envP) for s in C["eigvec"]]
    Mv = matmul(MP, [[x] for x in v])
    res = [ev(s, envP) for s in C["eig_res"]]
    for i in range(3):
        req(Mv[i][0] - envP["gam"] * v[i], res[i], "R4: eigenvector identity row " + str(i))
    # alpha3 = 9p3 + 27q3
    envX = {nm: sym(nm) for nm in ("x", "p2", "p3", "q3", "rp", "rq")}
    envX["P"] = ev(C["P_asym"], envX)
    envX["Q"] = ev(C["Q_asym"], envX)
    A_l = ev(R1_CLAIMS["A"], envX).to_lp()
    B_l = ev(R1_CLAIMS["B"], envX).to_lp()
    need(all(e <= -3 for e in A_l.exps("x")), "R4: A is not O(x^-3)")
    a4 = [v for mono in A_l.coeff("x", -4).t for v, _ in mono]
    need("rp" in a4 and "rq" in a4, "R4: tails of P, Q do not start at x^-4")
    need(A_l.coeff("x", -3).eq(ev(C["alpha3"], envX).to_lp()), "R4: alpha3 = 9p3 + 27q3")
    need(all(e <= -2 for e in B_l.exps("x")), "R4: B is not O(x^-2)")
    need(B_l.coeff("x", -2).eq(ev("9*p2", envX).to_lp()), "R4: B = 9p2/x^2 + ...")
    # Hagihara's constant: (2/(81 sqrt3)) (1+9p2)^(3/2) with s = 3t^2
    envT = {nm: sym(nm) for nm in ("t", "p3", "q3", "r3", "tau")}
    envT["p2"] = ev(C["p2_of_t"], envT)
    s_t = ev(C["s"], envT)
    req(s_t, ev(C["s_param"], envT), "R4: s = 1+9p2 = 3t^2")
    base = ev(C["hag_base"], envT).to_lp()
    root = LP.var("r3") * LP.var("t")          # sqrt(3 t^2) = sqrt(3) * t for t >= 0
    need((root * root).reduce_square("r3", 3).eq(base), "R4: base of the 3/2 power is not 3t^2")
    ex = Fraction(C["hag_exp"])
    need(ex.denominator == 2 and ex.numerator > 0, "R4: exponent not a half-integer")
    hag = (ev(C["hag_rat"], envT).to_lp()
           + ev(C["hag_coef"], envT).to_lp() * (root ** ex.numerator))
    hag = hag.reduce_square("r3", 3)
    c_t = ev(C["c_t"], envT).to_lp()
    need(hag.eq(c_t), "R4: Hagihara c = (p2+p3)/3 + 2t^3/27")
    envT["c"] = ev(C["c_t"], envT)
    envT["alpha3"] = ev(C["alpha3"], envT)
    envT["C"] = ev(C["C"], envT)
    req(ev(C["id_lhs"], envT), ev(C["id_rhs"], envT), "R4: 27(q3 + c) = C + 2t^3")
    req(ev(C["split_lhs"], envT), ev(C["split_rhs"], envT), "R4: (tau-t)^2(tau+2t)")
    envT["gam"] = 1 + envT["tau"]
    req(ev(C["Phi"], envT), ev(C["Phi_split"], envT), "R4: Phi(1+tau) split form")
    return ("Euler matrix exact, = I + M/n + O(n^-2), det(gI-M)=Phi, Phi(1+tau), alpha3, "
            "c = (p2+p3)/3 + 2t^3/27, 27(q3+c) = C+2t^3, (tau-t)^2(tau+2t), eigenvector (symbolic)")


# =====================================================================================
#                                         R5
# =====================================================================================
def check_R5():
    C = R5_CLAIMS
    env = {nm: sym(nm) for nm in ("g", "dg", "d2g", "A", "B", "h", "h1")}
    d3g = ev(R4_CLAIMS["rec"], env)
    Xn = [ev(s, env) for s in C["X"]]
    env1 = dict(env)
    env1["h"] = env["h1"]
    env1["g"] = env["g"] + env["dg"]
    env1["dg"] = env["dg"] + env["d2g"]
    env1["d2g"] = env["d2g"] + d3g
    Xn1 = [ev(s, env1) for s in C["X"]]
    env["sigma"] = ev(C["sigma"], env)
    T = evm(C["T"], env)
    TX = matmul(T, [[x] for x in Xn])
    for i in range(3):
        req(TX[i][0], Xn1[i], "R5: cube-root matrix row " + str(i))
    envM = {"mu": sym("mu")}
    M0 = evm(C["M0"], envM)
    Dm = det3([[(envM["mu"] if i == j else cst(0)) - M0[i][j] for j in range(3)]
               for i in range(3)])
    req(Dm, ev(C["M0_char"], envM), "R5: det(mu I - M0) = mu^3 + 1")
    v = [ev(s, envM) for s in C["M0_eigvec"]]
    Mv = matmul(M0, [[x] for x in v])
    res = [ev(s, envM) for s in C["M0_eig_res"]]
    for i in range(3):
        req(Mv[i][0] - envM["mu"] * v[i], res[i], "R5: M0 eigenvector row " + str(i))
    # omega = re + i*b with re = 1/2, b^2 = 3/4 (b = Im omega)
    re = num(C["re_omega"])
    bsq = num(C["im_omega_sq"])
    b = LP.var("b")
    # omega^3 = -1 and |omega| = 1 (so omega is a primitive 6th root of unity, e^{+-i pi/3})
    w2r, w2i = LP.const(re * re) - b * b, LP.const(2 * re) * b
    w3r = (w2r * re - w2i * b).reduce_square("b", bsq)
    w3i = (w2r * b + w2i * re).reduce_square("b", bsq)
    need(w3r.eq(-1) and w3i.is_zero(), "R5: omega^3 != -1")
    need(re * re + bsq == 1, "R5: |omega| != 1")
    need(re > 0, "R5: Re omega must be cos(pi/3) > 0")
    h = LP.var("h")
    real = 1 + h * re
    imag = h * b
    absq = (real * real + imag * imag).reduce_square("b", bsq)
    need(absq.eq(ev(C["abs_sq"], {"h": sym("h")}).to_lp()), "R5: |1+h omega|^2 = 1+h+h^2")
    for key in ("diff1", "diff2"):
        sub, rhs = C[key]
        envh = {"h": sym("h")}
        need((absq - ev(sub, envh).to_lp()).eq(ev(rhs, envh).to_lp()),
             "R5: (1+h+h^2) - " + sub + " = " + rhs)
    return ("cube-root matrix exact, det(mu I-M0)=mu^3+1, eigenvector, |1+h w|^2=1+h+h^2 and "
            "the two differences (symbolic, w^3=-1 with Re w=1/2, (Im w)^2=3/4)")


# =====================================================================================
#                                         R6
# =====================================================================================
def check_R6():
    C = R6_CLAIMS
    env = {nm: sym(nm) for nm in ("s", "p1", "p2", "q2", "gam")}
    env["a"] = ev(R2_CLAIMS["a"], env)
    env["p0"] = ev(R2_CLAIMS["p0"], env)
    env["k"] = ev(R2_CLAIMS["k"], env)
    for nm in ("beta1", "alpha2", "b"):
        env[nm] = ev(C[nm], env)
    for key in ("kb", "disc"):
        lhs, rhs = C[key]
        req(ev(lhs, env), ev(rhs, env), "R6: " + lhs + " = " + rhs)
    Ms = evm(C["Ms"], env)
    g = env["gam"]
    Dm = (g - Ms[0][0]) * (g - Ms[1][1]) - Ms[0][1] * Ms[1][0]
    req(Dm, ev(C["Ms_char"], env), "R6: det(gam I - M_s)")
    return ("k+beta1 = (a+p0+p1)/a^2, (k+beta1)^2+4k alpha2 = 4(3a-1)(q2+b)/a^4, char. poly of "
            "M_s (symbolic in s,p1,p2,q2 with a=(1+s)/3, p0=(s^2-1)/3)")


# =====================================================================================
#                                         R7
# =====================================================================================
def check_R7():
    C = R7_CLAIMS
    env = {nm: sym(nm) for nm in ("z", "u", "v", "p0", "q0", "Z")}
    Zs = env["Z"]
    prod = (Zs - env["z"]) * ((Zs - env["u"]) * (Zs - env["u"]) + env["v"] * env["v"])
    chi = ev(C["chi"], env)
    r1, r2, r3 = ev(C["vieta1"], env), ev(C["vieta2"], env), ev(C["vieta3"], env)
    # Vieta: prod - chi = -r1 Z^2 + r2 Z - r3
    req(prod - chi, -r1 * Zs * Zs + r2 * Zs - r3, "R7: Vieta relations do not match chi")
    # ideal-membership certificate: lhs - rhs = r2 - z*r1
    lhs, rhs = ev(C["lhs"], env), ev(C["rhs"], env)
    req(lhs - rhs, r2 - env["z"] * r1, "R7: u^2+v^2-z^2 = -p0-z (certificate)")
    # substitution as stated: u from z+2u=1, u^2+v^2 from the second relation
    envs = dict(env)
    envs["u"] = ev(C["u_from_v1"], env)
    req(ev(C["vieta1"], envs), 0, "R7: u from first relation")
    W = ev(C["uv_from_v2"], envs)
    req(W - env["z"] * env["z"], rhs, "R7: reduced identity")
    envc = dict(env)
    envc["Z"] = -env["p0"]
    req(ev(C["chi"], envc), ev(C["chi_at"], env), "R7: chi(-p0) = -p0^3 - q0")
    return "u^2+v^2-z^2 = -p0-z from Vieta (substitution + ideal certificate), chi(-p0) = -p0^3-q0"


# =====================================================================================
#                                    R8 (formal series)
# =====================================================================================
_CACHE = {}


def r8_series(case):
    key = "r8" + case
    if key in _CACHE:
        return _CACHE[key]
    if case == "a":
        T, step, j0 = CONFIG_T_A, R8_SETUP["a_eps_step"], R8_SETUP["a_j0"]
    else:
        T, step, j0 = CONFIG_T_B, R8_SETUP["b_eps_step"], R8_SETUP["b_j0"]
    dom = SerDom(T)
    eps = Ser([LP(), LP.const(1)], T)
    ninv = dom.pow(eps, step)                       # 1/n as a series in eps
    jmax = T // step
    zero = Ser([], T)
    beta_n, beta_n1, alpha_n, alpha_n1 = zero, zero, zero, zero
    for j in range(1, jmax + 1):
        nj = dom.pow(ninv, j)                       # n^-j
        nj1 = nj * binom_ser(Fraction(-j), ninv, T)  # (n+1)^-j = n^-j (1+1/n)^-j
        bj = LP.var("b" + str(j))
        beta_n = beta_n + nj.scale(bj)
        beta_n1 = beta_n1 + nj1.scale(bj)
        if j >= j0:
            aj = LP.var("a" + str(j))
            alpha_n = alpha_n + nj.scale(aj)
            alpha_n1 = alpha_n1 + nj1.scale(aj)
    kS = Ser([LP.var("k")], T)
    env_n = {"k": kS, "beta": beta_n, "alpha": alpha_n}
    env_n1 = {"k": kS, "beta": beta_n1, "alpha": alpha_n1}
    for e in (env_n, env_n1):
        for nm in ("nu", "zeta", "mu"):
            e[nm] = ev(R8_DEFS[nm], e, dom)
    env = dict(env_n)
    env["mu1"] = env_n1["mu"]
    env["nu1"] = env_n1["nu"]
    G = evm(R8_DEFS["G"], env, dom)
    R = evm(R8_DEFS["R"], env, dom)
    Ri = evm(R8_DEFS["Rinv_next"], env, dom)
    Rn1 = evm(R8_DEFS["R"], {"mu": env_n1["mu"], "nu": env_n1["nu"]}, dom)
    N = matmul(matmul(Ri, G), R)
    out = {"T": T, "dom": dom, "eps": eps, "N": N, "Ri": Ri, "Rn1": Rn1, "jmax": jmax}
    _CACHE[key] = out
    return out


def series_env(base, extra_syms):
    T = base["T"]
    env = {"e": base["eps"]}
    for nm in extra_syms:
        env[nm] = Ser([LP.var(nm)], T)
    return env


def check_series_claims(N, claims, env, dom, T, tag):
    for key, (expr, order) in claims.items():
        i, j = int(key[1]), int(key[2])
        need(isinstance(order, int) and order >= 1, tag + " bad order for " + key)
        need(order + 2 <= T, tag + ": truncation too shallow for " + key)
        cl = ev(expr, env, dom)
        for m in range(order):
            need(N[i][j].c[m].eq(cl.c[m]),
                 tag + ": " + key + " coefficient of eps^" + str(m) + " differs from claim")


def sharp_orders(N, claims, env, dom):
    out = []
    for key, (expr, order) in claims.items():
        i, j = int(key[1]), int(key[2])
        cl = ev(expr, env, dom)
        out.append((key, not (N[i][j].c[order] - cl.c[order]).is_zero()))
    return out


def check_R8():
    # exact symbolic part: R(n+1) R(n+1)^-1 = I, N00 = N01 = 1
    envR = {nm: sym(nm) for nm in ("mu1", "nu1")}
    Rn1 = evm(R8_DEFS["R"], {"mu": envR["mu1"], "nu": envR["nu1"]})
    Ri = evm(R8_DEFS["Rinv_next"], envR)
    for P1, P2 in ((Rn1, Ri), (Ri, Rn1)):
        Pm = matmul(P1, P2)
        for i in range(3):
            for j in range(3):
                req(Pm[i][j], 1 if i == j else 0, "R8: R(n+1)^-1 formula")
    env_n = {nm: sym(nm) for nm in ("k", "beta", "alpha")}
    env_n1 = {"k": env_n["k"], "beta": sym("betaP"), "alpha": sym("alphaP")}
    for e in (env_n, env_n1):
        for nm in ("nu", "zeta", "mu"):
            e[nm] = ev(R8_DEFS[nm], e)
    env = dict(env_n)
    env["mu1"] = env_n1["mu"]
    env["nu1"] = env_n1["nu"]
    Nx = matmul(matmul(evm(R8_DEFS["Rinv_next"], env), evm(R8_DEFS["G"], env)),
                evm(R8_DEFS["R"], env))
    for key, val in R8_EXACT.items():
        req(Nx[int(key[1])][int(key[2])], ev(val), "R8: " + key + " = " + val + " exactly")
    notes = []
    for case, claims in (("a", R8A_CLAIMS), ("b", R8B_CLAIMS)):
        base = r8_series(case)
        T, dom = base["T"], base["dom"]
        Pm = matmul(base["Rn1"], base["Ri"])
        for i in range(3):
            for j in range(3):
                d = Pm[i][j] - (1 if i == j else 0)
                need(d.valuation() is None, "R8(" + case + "): R(n+1) R(n+1)^-1 != I")
        syms = ["k"] + ["b" + str(j) for j in range(1, base["jmax"] + 1)] + \
               ["a" + str(j) for j in range(1, base["jmax"] + 1)]
        senv = series_env(base, syms)
        for key, val in R8_EXACT.items():
            ent = base["N"][int(key[1])][int(key[2])]
            need((ent - ev(val, senv, dom)).valuation() is None, "R8(" + case + "): " + key)
        check_series_claims(base["N"], claims, senv, dom, T, "R8(" + case + ")")
        notsharp = [k for k, sh in sharp_orders(base["N"], claims, senv, dom) if not sh]
        notes.append(case + ":" + ("all O() sharp" if not notsharp
                                   else "non-sharp " + ",".join(notsharp)))
    _CACHE["r8notes"] = notes
    return ("N = R(n+1)^-1 G R(n): exact N00=N01=1 and R(n+1)^-1; case (a) through eps^6, case "
            "(b) through eps^10, all leading coefficients and O(eps^m) claims exact [" +
            "; ".join(notes) + "]")


# =====================================================================================
#                                    R9 (K-transform)
# =====================================================================================
def r9_compute():
    if "r9" in _CACHE:
        return _CACHE["r9"]
    base = r8_series("b")
    T, dom, eps = base["T"], base["dom"], base["eps"]
    a1v = ev(R9_DEFS["a1"], {"k": sym("k"), "eta": sym("eta")}).to_lp()
    N = [[ent.map(lambda x: x.subst("a1", a1v)) for ent in row] for row in base["N"]]
    env = {"e": eps}
    for nm in ["k", "eta"] + ["b" + str(j) for j in range(1, base["jmax"] + 1)] + \
              ["a" + str(j) for j in range(2, base["jmax"] + 1)]:
        env[nm] = Ser([LP.var(nm)], T)
    env["w"] = binom_ser(Fraction(R9_DEFS["w_exp"]), eps * eps, T)   # (1+eps^2)^(-1/2)
    for i in range(3):
        for j in range(3):
            env["N" + str(i) + str(j)] = N[i][j]
    env["h"] = ev(R9_DEFS["h"], env, dom)
    env["h1"] = ev(R9_DEFS["h1"], env, dom)
    S = evm(R9_DEFS["S"], env, dom)
    env["c"] = ev(R9_DEFS["c"], env, dom)
    env["kp"] = ev(R9_DEFS["kp"], env, dom)
    env["kpp"] = ev(R9_DEFS["kpp"], env, dom)
    J = evm(R9_DEFS["K_unit"], env, dom)
    IpKn = [[(1 if i == j else 0) + env["kp"] * J[i][j] for j in range(2)] for i in range(2)]
    IpKn1 = [[(1 if i == j else 0) + env["kpp"] * J[i][j] for j in range(2)] for i in range(2)]
    det = IpKn[0][0] * IpKn[1][1] - IpKn[0][1] * IpKn[1][0]      # = 1 - kp^2
    need((det - (1 - env["kp"] * env["kp"])).valuation() is None, "R9: det(I+K) != 1-kappa'^2")
    inv = [[ser_div(IpKn[1][1], det), ser_div(-IpKn[0][1], det)],
           [ser_div(-IpKn[1][0], det), ser_div(IpKn[0][0], det)]]
    chk = matmul(IpKn, inv)
    for i in range(2):
        for j in range(2):
            need((chk[i][j] - (1 if i == j else 0)).valuation() is None,
                 "R9: (I+K)^-1 series inverse")
    Z = matmul(matmul(IpKn1, S), inv)
    out = {"Z": Z, "env": env, "dom": dom, "N": N, "S": S}
    _CACHE["r9"] = out
    return out


def check_R9():
    r = r9_compute()
    Z, env, dom = r["Z"], r["env"], r["dom"]
    O = R9_CLAIMS["O"]
    need(isinstance(O, int) and O + 2 <= Z[0][0].T, "R9: truncation too shallow")
    for i in range(2):
        for j in range(2):
            cl = ev(R9_CLAIMS["Z"][i][j], env, dom)
            for m in range(O):
                need(Z[i][j].c[m].eq(cl.c[m]),
                     "R9: Z[%d][%d] coefficient of eps^%d differs from claim" % (i, j, m))
    return ("Z = (I+K(n+1)) S (I+K(n))^-1 = [[1+(c/2)e^2, eta e],[-eta e, 1+(c/2)e^2]] + O(e^3) "
            "(series, coefficients Laurent in k, eta)")


# =====================================================================================
#                                    R10 (gap exponents)
# =====================================================================================
def r10_compute():
    if "r10" in _CACHE:
        return _CACHE["r10"]
    C = R10_CLAIMS
    out = {}
    a_val = ev(C["a"])
    k_at = ev(R2_CLAIMS["k"], {"a": a_val})
    req(k_at, ev(C["k_at_a"]), "R10: k = 3 - 1/a = 2 at a = 1")
    b1_at = ev(R6_CLAIMS["beta1"], {"p1": sym("p1"), "a": a_val})
    req(b1_at, ev(C["b1_at_a"], {"p1": sym("p1")}), "R10: beta1 = p1/a^2 = p1 at a = 1")
    kv = k_at.to_lp()
    b1v = b1_at.to_lp()

    def spec(lp):
        return lp.subst("k", kv).subst("b1", b1v)

    # --- Euler: slow = trace(M_s)/2 ; fast from |N22| (1+1/n)^m
    envM = {"k": sym("k"), "beta1": sym("beta1"), "alpha2": sym("alpha2")}
    Ms = evm(R6_CLAIMS["Ms"], envM)
    tr_half = (Ms[0][0] + Ms[1][1]) * cst(Fraction(1, 2))
    req(tr_half, ev(C["euler_slow_def"], envM), "R10: Re eig(M_s) = (k+beta1)/(2k)")
    envM2 = {"k": k_at, "beta1": b1_at, "alpha2": sym("alpha2")}
    Ms2 = evm(R6_CLAIMS["Ms"], envM2)
    slow_e = ((Ms2[0][0] + Ms2[1][1]) * cst(Fraction(1, 2))).to_lp()
    baseA = r8_series("a")
    N22 = baseA["N"][2][2].map(spec)
    c0 = N22.c[0].const_value()
    need(c0 is not None and c0 < 0, "R10: N22(eps=0) = 1-k is not a negative constant")
    fastser = (-N22) * binom_ser(Fraction(C["euler_m"]), baseA["eps"], baseA["T"])
    need(fastser.c[0].eq(1), "R10: |N22|(1+1/n)^m does not start with 1")
    fast_e = fastser.c[1]
    out["euler"] = (slow_e, fast_e, slow_e - fast_e)
    # --- sqrt(n): slow = (eps^2 coeff of det Z)/2 ; fast from |N22| (1+eps^2)^m
    r9 = r9_compute()
    Z = r9["Z"]
    detZ = Z[0][0] * Z[1][1] - Z[0][1] * Z[1][0]
    need(detZ.c[0].eq(1) and detZ.c[1].is_zero(), "R10: det Z != 1 + O(eps^2)")
    disc = (Z[0][0] - Z[1][1]) * (Z[0][0] - Z[1][1]) + (Z[0][1] * Z[1][0]).scale(4)
    need(disc.c[0].is_zero() and disc.c[1].is_zero() and
         disc.c[2].eq(LP.const(-4) * LP.var("eta", 2)),
         "R10: Z does not have a complex-conjugate eigenvalue pair (disc = -4 eta^2 eps^2)")
    slow_gen = detZ.c[2] * Fraction(1, 2)
    env_c = {"c": rlift(r9["env"]["c"].c[0]), "eta": sym("eta")}
    need(slow_gen.eq(ev(C["sqrt_slow_def"], env_c).to_lp()), "R10: slow = c/2 + eta^2/2")
    slow_s = spec(slow_gen)
    N22b = r9["N"][2][2].map(spec)
    c0 = N22b.c[0].const_value()
    need(c0 is not None and c0 < 0, "R10: sqrt case N22(0) not negative")
    eps = r9["env"]["e"]
    fastb = (-N22b) * binom_ser(Fraction(C["sqrt_m"]), eps * eps, eps.T)
    need(fastb.c[0].eq(1) and fastb.c[1].is_zero(), "R10: sqrt fast series start")
    fast_s = fastb.c[2]
    out["sqrt"] = (slow_s, fast_s, slow_s - fast_s)
    _CACHE["r10"] = out
    return out


def kappa_env():
    e = {"p1": sym("p1"), "eta": sym("eta")}
    e["kappa"] = ev(R10_CLAIMS["kappa"], e)
    return e


def check_R10():
    C = R10_CLAIMS
    r = r10_compute()
    envE = {"p1": sym("p1")}
    s, f, g = r["euler"]
    need(s.eq(ev(C["euler_slow"], envE).to_lp()), "R10: Euler slow exponent (2+p1)/4")
    need(f.eq(ev(C["euler_fast"], envE).to_lp()), "R10: Euler fast exponent p1/2+1/2")
    need(g.eq(ev(C["euler_gap"], envE).to_lp()), "R10: Euler gap -p1/4")
    ke = kappa_env()
    s, f, g = r["sqrt"]
    need(s.eq(ev(C["sqrt_slow"], ke).to_lp()), "R10: sqrt slow exponent 1/4+p1/4+3kappa/8")
    need(f.eq(ev(C["sqrt_fast"], ke).to_lp()), "R10: sqrt fast exponent p1/2+kappa/4+1/4")
    need(g.eq(ev(C["sqrt_gap"], ke).to_lp()), "R10: sqrt gap -p1/4+kappa/8")
    return ("a=1,k=2,b1=p1: Euler slow (2+p1)/4, fast p1/2+1/2, gap -p1/4; sqrt(n) slow "
            "c/2+eta^2/2 = 1/4+p1/4+3kappa/8, fast p1/2+kappa/4+1/4, gap -p1/4+kappa/8 "
            "(from the R8/R9 series, symbolic in p1, eta; kappa = 2 eta^2)")


# =====================================================================================
#                                         R11
# =====================================================================================
def check_R11():
    C = R11_CLAIMS
    env = {nm: sym(nm) for nm in ("L", "F0", "F1", "F2", "m")}
    env["F3"] = ev(C["F3"], env)
    env["F4"] = ev(C["F4"], env)
    env["F5"] = ev(C["F5"], env)
    req(env["F5"], ev(C["F5_closed"], env), "R11: F5 closed form")
    Ls = ev(C["L_star"])
    envs = dict(env)
    envs["L"] = Ls
    req(ev(C["F5_closed"], envs), ev(C["F5_at_star"], env), "R11: F5 at L = 3")
    # F5 < 0 for L >= L*, F0,F1,F2 > 0: with L = L* + m (m >= 0) every coefficient is <= 0
    envm = dict(env)
    envm["L"] = Ls + env["m"]
    lp = ev(C["F5_closed"], envm).to_lp()
    need(all(c <= 0 for c in lp.t.values()), "R11: F5 not sign-definite for L >= 3")
    need(any(c < 0 and all(v != "m" for v, _ in mm) for mm, c in lp.t.items()),
         "R11: F5 not strictly negative at L = 3")
    need(all(e >= 0 for e in lp.exps("m")), "R11: internal")
    return "F5 = -(L-3)F2 - (L-2)F1 - 2L F0, = -F1 - 6F0 at L=3, F5 < 0 for L >= 3 (symbolic)"


# =====================================================================================
#                                    R12 witnesses
# =====================================================================================
def hyp_rule(p0, p1, p2):
    lo = num(R12_RULES["hyp_p0_lo"])
    hi = num(R12_RULES["hyp_p0_hi"])
    p1hi = num(R12_RULES["hyp_p1_hi"])
    p2lo = num(R12_RULES["hyp_p2_lo"])
    return ((lo < p0 < hi) or (p0 == hi and p1 < p1hi) or (p0 == lo and p1 > 0)
            or (p0 == lo and p1 == 0 and p2 > p2lo) or (p0 == lo and p1 == 0 and p2 == p2lo))


_HYPB = {}


def hyp_def(P):
    if not _HYPB:
        _HYPB["lo"] = parse_ur(R12_RULES["hyp_lower"])
        _HYPB["up"] = parse_ur(R12_RULES["hyp_upper"])
    lt = lead_within(P - _HYPB["lo"], R12_RULES["hyp_lower_d"])
    low_ok = lt is None or lt[0] > 0
    ut = lead_within(_HYPB["up"] - P, R12_RULES["hyp_upper_d"])
    up_ok = ut is not None and ut[0] > 0
    return low_ok and up_ok


def check_R12_rules():
    # (i) hypothesis rule == definition (-1/3 - 1/(9x^2) <=_3 P <_2 1 - 2/x) on a grid
    for s0 in CONFIG_GRID_P0:
        for s1 in CONFIG_GRID_P1:
            for s2 in CONFIG_GRID_P2:
                for s3 in CONFIG_GRID_P3:
                    p0, p1, p2, p3 = Fraction(s0), Fraction(s1), Fraction(s2), Fraction(s3)
                    P = UR([p3, p2, p1, p0], [Fraction(0)] * 3 + [Fraction(1)])
                    need(hyp_rule(p0, p1, p2) == hyp_def(P),
                         "R12: hypothesis rule disagrees with its definition at p0..p3 = " +
                         s0 + "," + s1 + "," + s2 + "," + s3)
    # (ii) d of each case = 1 - (lowest exponent of x present in R_P)
    gen = {nm: sym(nm) for nm in ("a", "p0", "p1", "p2", "b", "c", "x")}
    for case in ("II1", "II2", "II3"):
        lp = ev(R12_RULES[case + "_RP"], gen).to_lp()
        need(R12_RULES[case + "_d"] == 1 - min(lp.exps("x")),
             "R12: d for " + case + " inconsistent with the precision of R_P")
    # (iii) sign rule: 27 (C + 2t^3)(C - 2t^3) = 27 C^2 - 4 s^3 with s = 3t^2
    env = {"C": sym("C"), "t": sym("t")}
    env["s"] = ev(R4_CLAIMS["s_param"], env)
    lhs = ev(R12_RULES["rule_lhs"], env)
    ll = lhs.to_lp()
    need(ll.coeff("C", 1).eq(1) and ll.coeff("C", 0).eq(ll.coeff("t", 3) * LP.var("t", 3)),
         "R12: rule lhs is not C + lambda t^3")
    lam = ll.coeff("t", 3).const_value()
    need(lam is not None and lam > 0, "R12: rule lhs coefficient")
    conj = env["C"] - cst(lam) * env["t"] * env["t"] * env["t"]
    req(cst(27) * lhs * conj, ev(R12_RULES["rule_cmp_l"], env) - ev(R12_RULES["rule_cmp_r"], env),
        "R12: C + 2t^3 < 0 <=> (C < 0 and 27C^2 > 4s^3) (factorisation)")
    return lam


def rule_negative(C, s):
    env = {"C": cst(C), "s": cst(s)}
    return C < 0 and num(R12_RULES["rule_cmp_l"], env) > num(R12_RULES["rule_cmp_r"], env)


def verdict_scan(Drat, d, irr):
    top, L = laurent(Drat, d + 2)
    start = top if top is not None else -d
    if irr is not None:
        start = max(start, irr[0])
    for e in range(start, -d, -1):
        c = L.get(e, Fraction(0)) if (top is not None and e <= top) else Fraction(0)
        if irr is not None and e == irr[0]:
            sg = sign_q_lam_t3(c, irr[1], irr[2])
            if sg != 0:
                return (sg, e, None)
        elif c != 0:
            return (sgn(c), e, c)
    return None


def true_lead_exp(Drat, irr, K):
    """Exact exponent of the leading term of Q - R_P (irrational x^-3 term included), i.e.
    Q - R_P = O(x^e) sharply; None if zero down to x^-K."""
    top, L = laurent(Drat, K)
    start = top if top is not None else -K
    if irr is not None:
        start = max(start, irr[0])
    for e in range(start, -K - 1, -1):
        c = L.get(e, Fraction(0)) if (top is not None and e <= top) else Fraction(0)
        if irr is not None and e == irr[0]:
            if sign_q_lam_t3(c, irr[1], irr[2]) != 0:
                return e
        elif c != 0:
            return e
    return None


def analyze_witness(wid):
    Ps, Qs = WITNESS_DEFS[wid]
    P = parse_ur(Ps)
    Q = parse_ur(Qs)
    D = {}
    for nm, R in (("P", P), ("Q", Q)):
        rts = nonneg_int_roots(R.den)
        need(not rts, wid + ": " + nm + " has a pole at x = " + str(rts))
    need(Q.num, wid + ": Q identically zero")
    zr = nonneg_int_roots(Q.num)
    need(not zr, wid + ": Q(n) = 0 at n = " + str(zr))
    K = CONFIG_LAURENT_K
    LPl = laurent(P, K)
    LQl = laurent(Q, K)
    D["_P"], D["_Q"], D["_LP"], D["_LQ"] = P, Q, LPl, LQl
    for j in range(5):
        D["p" + str(j)] = lcoef(LPl, -j, K)
        D["q" + str(j)] = lcoef(LQl, -j, K)
    p0, p1, p2, p3 = D["p0"], D["p1"], D["p2"], D["p3"]
    q0, q1, q2 = D["q0"], D["q1"], D["q2"]
    topP = LPl[0]
    hr = (topP is None or topP <= 0) and hyp_rule(p0, p1, p2)
    need(hr == hyp_def(P), wid + ": hypothesis rule and definition disagree")
    D["hyp"] = hr
    p0c = num(R12_RULES["p0_crit"])
    if topP is not None and topP > 0:
        case = "none"
    elif p0 > p0c:
        case = "II-1"
    elif p0 == p0c and p1 > 0:
        case = "II-2"
    elif p0 == p0c and p1 == 0:
        case = "II-3"
    else:
        case = "none"
    D["case"] = case
    need(case != "none", wid + ": not covered by Theorem 3.1 (II)")
    Pr, Qr = ur_to_rat(P), ur_to_rat(Q)
    A = rat_to_ur(ev(R1_CLAIMS["A"], {"P": Pr, "Q": Qr}))
    B = rat_to_ur(ev(R1_CLAIMS["B"], {"P": Pr}))
    D["A_lead"] = lead_term(A)
    D["B_lead"] = lead_term(B)
    xs = sym("x")
    irr = None
    if case == "II-1":
        s = rat_sqrt(num(R12_RULES["II1_s_sq"], {"p0": cst(p0)}))
        need(s is not None and s > 0, wid + ": s = sqrt(1+3p0) not a positive rational")
        a = num(R12_RULES["II1_a"], {"s": cst(s)})
        need(a == num(R2_CLAIMS["a"], {"s": cst(s)}), wid + ": a mismatch")
        ce = {"s": cst(s), "a": cst(a), "p0": cst(p0), "p1": cst(p1), "p2": cst(p2),
              "q1": cst(q1), "q2": cst(q2), "x": xs}
        k = num(R2_CLAIMS["k"], ce)
        r0 = num(R2_CLAIMS["r0"], ce)
        b = num(R12_RULES["II1_b"], ce)
        need(b == num(R6_CLAIMS["b"], ce), wid + ": b(4s) != b(4(3a-1))")
        ce["b"] = cst(b)
        ce["k"] = cst(k)
        RP = rat_to_ur(ev(R12_RULES["II1_RP"], ce))
        need(lcoef(laurent(RP, K), 0, K) == r0, wid + ": R_P constant != r0")
        beta1 = num(R6_CLAIMS["beta1"], ce)
        alpha1 = num(R12_FORMULAS["alpha1"], ce)
        alpha2 = num(R6_CLAIMS["alpha2"], ce)
        ce["beta1"], ce["alpha1"], ce["alpha2"] = cst(beta1), cst(alpha1), cst(alpha2)
        disc = num(R6_CLAIMS["disc"][0], ce)
        need(disc == num(R6_CLAIMS["disc"][1], ce), wid + ": R6 discriminant identity")
        kap = num(R12_FORMULAS["kappa"], ce)
        q2b = num(R12_FORMULAS["q2+b"], ce)
        # alpha(n), beta(n) as exact rational functions -> Laurent coefficients
        fe = {"P": Pr, "Q": Qr, "a": cst(a), "p0": cst(p0), "r0": cst(r0)}
        Lal = laurent(rat_to_ur(ev(R2_CLAIMS["alpha"], fe)), K)
        Lbe = laurent(rat_to_ur(ev(R2_CLAIMS["beta"], fe)), K)
        need(lcoef(Lal, -1, K) == alpha1 and lcoef(Lal, -2, K) == alpha2,
             wid + ": alpha1/alpha2 formula vs expansion of alpha(n)")
        need(lcoef(Lbe, -1, K) == beta1 and lcoef(Lbe, 0, K) == 0,
             wid + ": beta1 formula vs expansion of beta(n)")
        D.update({"s": s, "a": a, "k": k, "r0": r0, "b": b, "q2+b": q2b, "beta1": beta1,
                  "alpha1": alpha1, "alpha2": alpha2, "disc": disc, "kappa": kap})
        if a == num(R10_CLAIMS["a"]) and lcoef(Lal, 0, K) == 0:
            r10 = r10_compute()
            if alpha1 == 0:
                gap = r10["euler"][2].subst("p1", p1).const_value()
                D["gap_env"] = {"p1": cst(p1)}
            elif alpha1 < 0:
                eta_sq = fdiv(kap, k)          # kappa = k eta^2
                gap = r10["sqrt"][2].subst("p1", p1).reduce_square("eta", eta_sq).const_value()
                D["gap_env"] = {"p1": cst(p1), "kappa": cst(kap)}
            else:
                gap = None
            D["gap"] = gap
        d = R12_RULES["II1_d"]
        Drat = Q - RP
    elif case == "II-2":
        RP = rat_to_ur(ev(R12_RULES["II2_RP"], {"p1": cst(p1), "x": xs}))
        d = R12_RULES["II2_d"]
        D["r0"] = lcoef(laurent(RP, K), 0, K)
        Drat = Q - RP
    else:
        s = num(R4_CLAIMS["s"], {"p2": cst(p2)})
        need(s >= 0, wid + ": s = 1+9p2 < 0")
        D["s"] = s
        ct = ev(R4_CLAIMS["c_t"], {"p2": cst(p2), "p3": cst(p3), "t": sym("t")}).to_lp()
        need(sorted(set(ct.exps("t"))) in ([0, 3], [3]), wid + ": c(t) shape")
        crat = ct.coeff("t", 0).const_value()
        ct3 = ct.coeff("t", 3).const_value()
        tmpl = ev(R12_RULES["II3_RP"], {"p2": cst(p2), "c": sym("c"), "x": xs}).to_lp()
        R0 = tmpl.coeff("c", 0)
        R1 = tmpl.coeff("c", 1)
        need(len(R1.t) == 1, wid + ": R_P not affine-monomial in c")
        (m1, lam1), = R1.t.items()
        e1 = lp_to_dict(LP({m1: Fraction(1)}), "x")
        (e1,) = list(e1)
        RP = rat_to_ur(Rat(R0 + R1 * crat))
        D["r0"] = lcoef(laurent(RP, K), 0, K)
        Drat = Q - RP
        d = R12_RULES["II3_d"]
        lam = -ct3 * lam1
        t_sq = num(R12_RULES["t_sq"], {"s": cst(s)})
        irr = (e1, lam, t_sq)
        tr = rat_sqrt(t_sq)
        if tr is not None:
            # t = sqrt(s/3) rational: c and q3 + c are rational numbers
            D["t"] = tr
            D["c"] = crat + ct3 * tr * tr * tr
            D["q3+c"] = D["q3"] + D["c"]
        # alpha3, C, Phi from the expansion of A = 9P+27Q+2
        LA = laurent(A, K)
        if all(lcoef(LA, -j, K) == 0 for j in range(0, 3)) and (LA[0] is None or LA[0] <= 0):
            alpha3 = lcoef(LA, -3, K)
            D["alpha3"] = alpha3
            Cc = num(R4_CLAIMS["C"], {"p2": cst(p2), "alpha3": cst(alpha3)})
            D["C"] = Cc
            D["disc43"] = num(R12_FORMULAS["disc43"], {"s": cst(s), "C": cst(Cc)})
            if "t" in D:
                D["C+2t3"] = num(R12_RULES["rule_lhs"], {"C": cst(Cc), "t": cst(D["t"])})
            envg = {"gam": sym("gam"), "p2": cst(p2), "alpha3": cst(alpha3)}
            MP = evm(R4_CLAIMS["M"], envg)
            D["Phi"] = D["Phi_factored"] = det3([[(envg["gam"] if i == j else cst(0)) - MP[i][j]
                              for j in range(3)] for i in range(3)])
            LD = laurent(Drat, K)
            if all(lcoef(LD, -j, K) == 0 for j in range(0, 3)) and (LD[0] is None or LD[0] <= 0):
                # matched case: 27 (q3 + c) = C + 2 t^3 decides the x^-3 comparison
                need(27 * lcoef(LD, e1, K) == Cc, wid + ": 27(q3 + c_rational) != C")
                need(27 * lam == check_R12_rules_lam(), wid + ": t^3 coefficient mismatch")
                bis = sign_q_lam_t3(lcoef(LD, e1, K), lam, t_sq)
                need((bis < 0) == rule_negative(Cc, s),
                     wid + ": sign rule (C<0 and 27C^2>4s^3) disagrees with exact bisection")
    res = verdict_scan(Drat, d, irr)
    fails = res is not None and res[0] < 0
    D["verdict"] = "fails" if fails else "holds"
    D["order"] = res[1] if fails else None
    D["QmR_lead"] = (res[2], res[1]) if (res is not None and res[2] is not None) else None
    D["d"] = d
    D["QmR_O"] = true_lead_exp(Drat, irr, K)
    chi_env = {"Z": cst(-p0), "p0": cst(p0), "q0": cst(q0)}
    D["chi_arg"] = -p0
    D["chi_val"] = num(R7_CLAIMS["chi"], chi_env)
    need(D["chi_val"] == num(R7_CLAIMS["chi_at"], chi_env), wid + ": chi(-p0) formula")
    D["chi_pos"] = D["chi_val"] > 0
    if "r0" in D:
        D["q0_lt_r0"] = q0 < D["r0"]
    lq = lead_term(Q)
    D["Q_to_minus_inf"] = lq[1] >= 1 and lq[0] < 0
    return D


def check_R12_rules_lam():
    if "lam" not in _CACHE:
        _CACHE["lam"] = check_R12_rules()
    return _CACHE["lam"]


def check_R12():
    check_R12_rules_lam()
    return ("threshold rules: hypothesis rule == definition on a " +
            str(len(CONFIG_GRID_P0) * len(CONFIG_GRID_P1) * len(CONFIG_GRID_P2) *
                len(CONFIG_GRID_P3)) +
            "-point grid, d = 1 - min exponent of R_P, 27(C+2t^3)(C-2t^3) = 27C^2-4s^3")


def compare_claim(wid, key, claimed, D):
    if key in ("bound_n0", "Q_le", "absP_le", "P_le_lemma", "Q_le_lemma"):
        return
    if key == "gap_formula":
        need(D.get("gap") is not None and "gap_env" in D, wid + ": no gap computed")
        need(num(claimed, D["gap_env"]) == D["gap"], wid + ": gap formula " + claimed)
        return
    need(key in D and D[key] is not None, wid + ": no computed value for " + key)
    v = D[key]
    if isinstance(claimed, bool):
        need(isinstance(v, bool) and v == claimed, wid + ": " + key + " is " + str(v))
    elif isinstance(claimed, int):
        need(isinstance(v, int) and not isinstance(v, bool) and v == claimed,
             wid + ": " + key + " = " + str(v) + " != " + str(claimed))
    elif isinstance(claimed, tuple):
        need(v[0] == num(claimed[0]) and v[1] == claimed[1],
             wid + ": " + key + " = " + str(v[0]) + " x^" + str(v[1]))
    elif key in ("case", "verdict"):
        need(v == claimed, wid + ": " + key + " = " + str(v) + " != " + claimed)
    elif key in ("Phi", "Phi_factored"):
        req(v, ev(claimed, {"gam": sym("gam")}), wid + ": Phi(gam) != " + claimed)
    else:
        need(v == num(claimed), wid + ": " + key + " = " + str(v) + " != " + claimed)


def make_witness_check(wid):
    def fn():
        check_R12_rules_lam()
        D = analyze_witness(wid)
        P, Q = D["_P"], D["_Q"]
        if wid in WITNESS_SAME_P:
            need(WITNESS_SAME_P[wid] != wid and WITNESS_SAME_P[wid] not in WITNESS_SAME_P,
                 wid + ": 'same P' must point to a row with an explicitly written P")
            other = parse_ur(WITNESS_DEFS[WITNESS_SAME_P[wid]][0])
            need(P.same(other), wid + ": P differs from " + WITNESS_SAME_P[wid])
        pins = PIN_LAURENT[wid]
        for nm, L, pin in (("P", D["_LP"], pins[0]), ("Q", D["_LQ"], pins[1])):
            top, vals = pin
            need(L[0] == top, wid + ": top exponent of " + nm)
            for i, sv in enumerate(vals):
                need(lcoef(L, top - i, CONFIG_LAURENT_K) == Fraction(sv),
                     wid + ": pinned Laurent coefficient of " + nm)
            need(top - len(vals) + 1 == -4, wid + ": pin range")
        claims = WITNESS_CLAIMS[wid]
        for key, cl in claims.items():
            compare_claim(wid, key, cl, D)
        need("verdict" in claims and "case" in claims and claims.get("hyp") is True,
             wid + ": incomplete claim row")
        if D["verdict"] == "fails" and "order" not in claims:
            need(claims.get("Q_to_minus_inf") is True and D["order"] >= 1,
                 wid + ": failure order not stated")
        extra = ""
        if "bound_n0" in claims:
            n0 = int(num(claims["bound_n0"]))
            qle, ple = num(claims["Q_le"]), num(claims["absP_le"])
            pl, ql = num(claims["P_le_lemma"]), num(claims["Q_le_lemma"])
            prove_le(Q, qle, n0, wid + ": Q <= " + claims["Q_le"] + " for n >= n0")
            prove_le(P, ple, n0, wid + ": P <= |P| bound")
            prove_le(-P, ple, n0, wid + ": -P <= |P| bound")
            prove_le(P, pl, n0, wid + ": P <= 1 (Lemma)")
            prove_le(Q, ql, n0, wid + ": Q <= -3 (Lemma)")
            need(peval(Q.num, n0) == qle * peval(Q.den, n0), wid + ": Q bound not attained")
            need(ple == pl, wid + ": |P| bound is not the Lemma P-bound")
            need(qle <= ql, wid + ": Q bound does not imply the Lemma bound")
            lstar = num(R11_CLAIMS["L_star"])
            need(ql == -lstar, wid + ": Lemma Q-bound != -L* of R11")
            f3 = ev(R11_CLAIMS["F3"], {nm: sym(nm) for nm in ("F0", "F1", "F2", "L")}).to_lp()
            need(f3.coeff("F1", 1).const_value() == pl, wid + ": Lemma P-bound != R11 coefficient")
            extra = "; Q <= -5, |P| <= 1, P <= 1, Q <= -3 proved for all n >= 4"
        if D["verdict"] == "fails":
            vd = "Q >=_%d R_P FAILS at x^%d" % (D["d"], D["order"])
        else:
            vd = "Q >=_%d R_P HOLDS" % D["d"]
        return ("%s, hypothesis of Conj. 3.3 holds, no poles/zeros on N, %s; %d listed items "
                "exact%s" % (D["case"], vd, len(claims), extra))
    return fn


# =====================================================================================
#                                          main
# =====================================================================================
def main():
    try:
        self_audit()
    except CheckFailure as ex:
        print("FAIL: " + str(ex))
        return 1
    checks = [("R1", check_R1), ("R2", check_R2), ("R3", check_R3), ("R4", check_R4),
              ("R5", check_R5), ("R6", check_R6), ("R7", check_R7), ("R8", check_R8),
              ("R9", check_R9), ("R10", check_R10), ("R11", check_R11), ("R12", check_R12)]
    checks += [(w, make_witness_check(w)) for w in WITNESS_ORDER]
    need_names = [w for w in WITNESS_ORDER]
    failures = []
    for name, fn in checks:
        try:
            desc = fn()
            print(name + " OK " + desc)
        except CheckFailure as ex:
            print("FAIL: " + name + ": " + str(ex))
            failures.append(name)
        except Exception as ex:  # any internal error is a failure too
            print("FAIL: " + name + ": internal error " + type(ex).__name__ + ": " + str(ex))
            failures.append(name)
    if failures or len(need_names) != 16 or set(WITNESS_ORDER) != set(WITNESS_DEFS):
        print("INDEPENDENT RECHECK: FAILED (" + ", ".join(failures) + ")")
        return 1
    print(FINAL_LINE)
    return 0


if __name__ == "__main__":
    sys.exit(main())
