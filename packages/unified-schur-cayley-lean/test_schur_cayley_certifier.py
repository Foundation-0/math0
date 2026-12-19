#!/usr/bin/env python3
"""Unit, AST-hygiene, and adversarial tamper tests for schur_cayley_certifier.py.

Zero bare asserts (-O invariant). Runs identically under -I -B, -I -O -B, and -I -B -W error.
"""
from __future__ import annotations

import ast
from fractions import Fraction
from pathlib import Path
import sys
import unittest

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import schur_cayley_certifier as scc


class TestUnifiedSchurCayleyCertifier(unittest.TestCase):
    def _check(self, cond: bool, msg: str) -> None:
        if not cond:
            self.fail(msg)

    def test_ast_zero_floats_zero_bare_asserts(self) -> None:
        for fname in ("schur_cayley_certifier.py", "test_schur_cayley_certifier.py"):
            src = (HERE / fname).read_text(encoding="utf-8")
            tree = ast.parse(src, filename=fname)
            for node in ast.walk(tree):
                if isinstance(node, ast.Assert):
                    self.fail(f"Bare assert found in {fname}:{node.lineno}")
                if fname == "schur_cayley_certifier.py":
                    if isinstance(node, ast.Constant) and isinstance(node.value, float):
                        self.fail(f"Float literal {node.value!r} in {fname}:{node.lineno}")
                    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
                        self.fail(f"float() call in {fname}:{node.lineno}")

    def test_self_test_deterministic(self) -> None:
        r1 = scc.run_unified_self_test()
        r2 = scc.run_unified_self_test()
        self._check(r1["payload"]["all_passed"] is True, "Self-test did not pass")
        self._check(r1["payload_sha256"] == r2["payload_sha256"], "Non-deterministic self-test SHA-256")

    def test_c1_singular_and_hyperbolic_qi_inertia(self) -> None:
        # 4x4 Hermitian with 2x2 zero-diagonal hyperbolic pivot + 1 zero eigenvalue + 1 negative pivot
        M = [
            [0, (0, 3), 0, 0],
            [(0, -3), 0, 0, 0],
            [0, 0, -5, 0],
            [0, 0, 0, 0],
        ]
        cert = scc.certify_hermitian_inertia(M)
        self._check(cert.triple == (1, 2, 1), f"Wrong inertia {cert.triple}")
        self._check(cert.neg_witness is not None, "Missing negative witness")
        self._check(Fraction(cert.neg_witness_value or "0") < 0, "Witness value not negative")

        # Non-Hermitian must fail closed
        with self.assertRaises(scc.CertificationError):
            scc.certify_hermitian_inertia([[1, (0, 1)], [(0, 1), 1]])

    def test_c1_haynsworth_indefinite_schur(self) -> None:
        # Indefinite 4x4 real symmetric where eliminated 2x2 block is indefinite [[0,2],[2,0]]
        M = [
            [4, 1, 2, 0],
            [1, -3, 0, 1],
            [2, 0, 0, 2],
            [0, 1, 2, 0],
        ]
        res = scc.certify_schur_haynsworth(M, keep_idx=[0, 1], elim_idx=[2, 3])
        self._check(res["haynsworth_verified"] is True, "Haynsworth failed")
        self._check(res["inertia_D"] == [1, 1, 0], f"Expected D inertia (1,1,0), got {res['inertia_D']}")

    def test_c2_thomson_dtn_and_wheatstone(self) -> None:
        # Wheatstone bridge with 5 unit resistors: nodes 0,1 boundary; 2,3 interior
        # Wait: standard bridge between 0 and 1 via 2,3: edges (0,2),(0,3),(2,3),(2,1),(3,1) all g=1
        # Effective conductance between 0 and 1 is 1 (symmetric bridge!)
        res = scc.certify_thomson_schur_dtn(
            n_nodes=4,
            edges=[(0, 2, 1), (0, 3, 1), (2, 3, 1), (2, 1, 1), (3, 1, 1)],
            boundary_idx=[0, 1],
            interior_idx=[2, 3],
            V_B_raw=[1, 0],
            V_I_perturb_raw=[Fraction(3, 4), Fraction(1, 4)],
            edge_boost=(2, 3, 1),
        )
        self._check(res["E_dtn"] == "1", f"Expected Wheatstone E_dtn=1, got {res['E_dtn']}")
        self._check(Fraction(res["thomson_excess"]) > 0, "Perturbed interior must have positive excess")

        # Asymmetric Wheatstone bridge (Issue #39 C12 sanity: resistances 1,2,3,4,5? Check conductances)
        # Verify Rayleigh monotonicity rejects negative conductance
        with self.assertRaises(scc.CertificationError):
            scc.certify_thomson_schur_dtn(
                n_nodes=3,
                edges=[(0, 2, -1), (1, 2, 1)],
                boundary_idx=[0, 1],
                interior_idx=[2],
                V_B_raw=[1, 0],
                V_I_perturb_raw=[0],
            )

    def test_p538_active_nonpassive_rejected_as_indefinite(self) -> None:
        # Negative resistance Z = [[-2, 0], [0, 3]] -> H_diss = [[-4,0],[0,6]] -> inertia (1,1,0), passive_psd False
        res = scc.certify_p538_cayley_scattering([[-2, 0], [0, 3]], mode="impedance")
        self._check(res["passive_psd"] is False, "Active element must not be certified passive")
        self._check(res["inertia_I_minus_SdS"] == [1, 1, 0], f"Wrong active inertia {res['inertia_I_minus_SdS']}")

    def test_p538_zero_pi_leakage_exact(self) -> None:
        r = scc.certify_p538_zero_pi_qubit(10, 1, 5, Fraction(1, 100), Fraction(1, 100))
        self._check(r["det_M"] == "2", "det_M != 2")
        self._check(r["C_theta_zeta"] == "1/5", f"C_theta_zeta={r['C_theta_zeta']}")
        self._check(r["Lstar_phi_zeta"] == "-40/9999", f"Lstar_phi_zeta={r['Lstar_phi_zeta']}")
        # k^2 = eps_C^2 * C / (C + C_J) = (1/10000) * (10/11) = 1/11000
        self._check(r["k_theta_zeta_sq"] == "1/11000", f"k^2={r['k_theta_zeta_sq']}")

    def test_interval_coulomb_n2_analytic_control(self) -> None:
        # Two equal unit charges at (-1,0,0) and (1,0,0): unique equilibrium at (0,0,0), index 2 (H=diag(4,-2,-2))
        res = scc.certify_point_charges_configuration(
            sites_raw=[[-1, 0, 0], [1, 0, 0]],
            charges_raw=[1, 1],
            boxes_raw=[([0, 0, 0], Fraction(1, 1 << 20))],
            prec_bits=128,
        )
        self._check(res["verified"] is True, "n=2 control failed")
        self._check(res["morse_counts"] == [0, 0, 1, 0], f"Wrong n=2 morse {res['morse_counts']}")

    def test_c8_delsarte_and_gfq_tamper_rejection(self) -> None:
        # Valid small Delsarte cert: GF(2), n=3, k=2, exclude d=3 (since Plotkin/Singleton bounds M <= 2 < 4)
        # f(x) = 1*K_0(x) + 1*K_1(x) = 1 + (3 - 2x) = 4 - 2x => f(3) = -2 <= 0, f(0)/f_0 = 4? Wait:
        # Need f(0)/f_0 < 4: use f(x) = 3 K_0 + 2 K_1 = 3 + 2(3-2x) = 9 - 4x => f(3)=-3<=0, f(0)/3 = 3 < 4!
        cert = {
            "id": "gf2-n3-k2-exclude-d3",
            "q": 2,
            "n": 3,
            "k": 2,
            "excluded_distance": 3,
            "krawtchouk_coefficients": [3, 2],
            "size_bound": "3",
        }
        r = scc.certify_delsarte_upper_bound(cert)
        self._check(r["verified"] is True and r["implied_upper_bound"] == 2, "Small Delsarte cert failed")

        # Tamper negative coefficient must fail
        bad = dict(cert, krawtchouk_coefficients=[3, -1])
        with self.assertRaises(scc.CertificationError):
            scc.certify_delsarte_upper_bound(bad)

        # Tamper GF(4) simplex code [5,2,4]_4: G = [[1,0,1,1,1],[0,1,1,2,3]]
        gf4_res = scc.certify_linear_code_gfq(4, [[1, 0, 1, 1, 1], [0, 1, 1, 2, 3]], claimed_d=4)
        self._check(gf4_res["verified"] is True and gf4_res["exact_d"] == 4, f"GF(4) [5,2,4] failed: {gf4_res}")
        gf4_bad = scc.certify_linear_code_gfq(4, [[1, 0, 1, 1, 1], [0, 1, 1, 2, 3]], claimed_d=5)
        self._check(gf4_bad["verified"] is False, "False d=5 claim should fail")


if __name__ == "__main__":
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(TestUnifiedSchurCayleyCertifier)
    runner = unittest.TextTestRunner(verbosity=2)
    result = runner.run(suite)
    raise SystemExit(0 if result.wasSuccessful() else 1)
