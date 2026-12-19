"""Independent negative controls for the four-dimensional LP witnesses."""

from fractions import Fraction as Q

from lattice_certs.gap import MASSES, NODES, ROOTS, certify_gap, dual_bound, primal_bound


def _reject(message, function, *args):
    try:
        function(*args)
    except ValueError as error:
        if str(error) == message:
            return
        raise
    raise RuntimeError(f"invalid certificate accepted, expected {message}")


def run_tests():
    if certify_gap()["lp_integer_bound"] != 25:
        raise RuntimeError("unexpected bound")
    _reject("quadratic positivity failed", primal_bound, (Q(0),) * 3)
    _reject("infeasible Gegenbauer coefficients", primal_bound,
            (ROOTS[0] + Q(1, 1000), *ROOTS[1:]))
    _reject("nonpositive dual mass", dual_bound, NODES, (-MASSES[0], *MASSES[1:]))
    _reject("dual node off interval", dual_bound, (*ROOTS, Q(2, 3)), MASSES)
    _reject("dual node outside tail estimate", dual_bound,
            (Q(-9, 10), *NODES[1:]), MASSES)
    _reject("dual tail exceeds degree cutoff", dual_bound, NODES, tuple(2 * m for m in MASSES))
    _reject("negative dual moment", dual_bound, NODES, (MASSES[0] + Q(1, 100), *MASSES[1:]))
