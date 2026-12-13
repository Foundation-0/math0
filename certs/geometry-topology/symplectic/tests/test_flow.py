"""Independent oscillator recurrences and exact series checks."""

from fractions import Fraction as Q
import unittest

from symplectic.flow import EULER, MIDPOINT, RATIONAL_FOURTH, VERLET, replay, step, yoshida
from symplectic.matrix import bareiss


def verlet_pair(q, p, k, h):
    half = p - h*k*q/2
    q = q + h*half
    return q, half - h*k*q/2


def series(values):
    """Convert samples at h=1,...,d+1 to coefficients through degree five.

    The kth Newton basis polynomial is (h-1)...(h-k)/k!. Its multiplier
    is the kth forward difference at 1. The input has degree at most d.
    """
    basis = [Q(1)] + [Q(0)]*5
    result = [Q(0)]*6
    for k in range(1, len(values) + 1):
        result = [x + values[0]*b for x, b in zip(result, basis)]
        values = [y - x for x, y in zip(values, values[1:])]
        basis = [u/k - v for u, v in zip([Q(0)] + basis, basis)]
    return result


def cubic_product(u, v):
    """Coefficients after replacing c^3 and c^4 by 2 and 2c."""
    a, b, c = u
    d, e, f = v
    return a*d + 2*(b*f + c*e), a*e + b*d + 2*c*f, a*f + b*e + c*d


class OscillatorTests(unittest.TestCase):
    def test_euler_area_and_energy(self):
        k, h = Q(9, 4), Q(2, 7)
        t, d, positive = step(EULER, ((k,),), h)
        self.assertFalse(positive)
        self.assertEqual(t, ((1, h), (-k*h, 1)))
        self.assertEqual(bareiss(t), Q(58, 49))
        q, p = Q(2, 3), Q(-3, 5)
        (u, v), e, final = replay(EULER, t, d, (q, p), 37)
        self.assertEqual(e, (k*q*q + p*p)/2)
        self.assertEqual(final, (k*u*u + v*v)/2)
        self.assertEqual(final, e * Q(58, 49)**37)

    def test_verlet_threshold_and_midpoint(self):
        for h in (Q(1999, 1000), Q(2), Q(2001, 1000), Q(17)):
            t, d, positive = step(VERLET, ((1,),), h)
            trace = t[0][0] + t[1][1]
            self.assertEqual(trace, 2 - h*h)
            self.assertEqual(d, ((1 - h*h/4, 0), (0, 1)))
            self.assertEqual(positive, h < 2)
            self.assertEqual(abs(trace) > 2, h > 2)
            self.assertEqual(bareiss(t), 1)
            mid, physical, positive = step(MIDPOINT, ((1,),), h)
            self.assertTrue(positive)
            self.assertEqual(physical, ((1, 0), (0, 1)))
            self.assertLess(abs(mid[0][0] + mid[1][1]), 2)
            self.assertEqual(bareiss(mid), 1)
        # At the double root -1 the Jordan block permits linear growth.
        t, d, _ = step(VERLET, ((1,),), 2)
        self.assertEqual(replay(VERLET, t, d, (0, 1), 19), ((38, -1), Q(1, 2), Q(1, 2)))

    def test_coupled_normal_coordinates(self):
        # Sum and difference coordinates diagonalize K with eigenvalues 3 and 1.
        k, h = ((2, 1), (1, 2)), Q(2, 5)
        z = (Q(3, 2), Q(1, 3), Q(-5, 7), Q(2, 9))
        for method in (EULER, VERLET, MIDPOINT, RATIONAL_FOURTH):
            t, d, positive = step(method, k, h)
            self.assertEqual(positive, method != EULER)
            jac = (1 + h*h)*(1 + 3*h*h) if method == EULER else 1
            self.assertEqual(bareiss(t), jac)
            end, e, final = replay(method, t, d, z, 1)
            if method == EULER:
                self.assertGreater(final, e)
            else:
                self.assertEqual(final, e)
            for s, stiffness in ((1, 3), (-1, 1)):
                q, p = z[0] + s*z[1], z[2] + s*z[3]
                u, v = end[0] + s*end[1], end[2] + s*end[3]
                if method == MIDPOINT:
                    self.assertEqual(2*(u-q), h*(p+v))
                    self.assertEqual(2*(v-p), -h*stiffness*(q+u))
                elif method == EULER:
                    self.assertEqual((u, v), (q + h*p, p - h*stiffness*q))
                else:
                    times = (h,) if method == VERLET else (h/6,)*4 + (-h/3,) + (h/6,)*4
                    for dt in times:
                        q, p = verlet_pair(q, p, stiffness, dt)
                    self.assertEqual((u, v), (q, p))

    def test_replay_checks_each_intermediate_energy(self):
        # Verlet returns to the starting state in six steps. Replacing
        # the shadow by physical energy must still fail at an earlier step.
        t, d, _ = step(VERLET, ((1,),), 1)
        self.assertEqual(replay(VERLET, t, d, (1, 0), 6), ((1, 0), Q(3, 8), Q(3, 8)))
        with self.assertRaises(ArithmeticError):
            replay(VERLET, t, ((1, 0), (0, 1)), (1, 0), 6)
        with self.assertRaises(ArithmeticError):
            replay(EULER, t, d, (1, 0), 1)
        for z, n in (((0, 0), 1), ((1,), 3), ((0, 1), 0), ((0, 1), 100001)):
            with self.assertRaises(ValueError):
                replay(VERLET, t, d, z, n)

    def test_replay_input_and_growth_limits(self):
        t, d, _ = step(MIDPOINT, ((1,),), 2)
        for method in (True, -1, 4):
            with self.assertRaises(ValueError):
                replay(method, t, d, (1, 0), 1)
        with self.assertRaises(ValueError):
            replay(MIDPOINT, t, ((1,),), (1, 0), 1)
        with self.assertRaises(TypeError):
            replay(MIDPOINT, (("0", 1), (-1, 0)), d, (1, 0), 1)
        huge, d, _ = step(EULER, ((1,),), 1 << 64)
        with self.assertRaises(OverflowError):
            replay(EULER, huge, d, (1, 0), 70)

    def test_bad_inputs(self):
        for k in (((0,),), ((-2,),), ((2, 1), (1, 0)), ((1, 2), (0, 1))):
            with self.assertRaises(ValueError):
                step(MIDPOINT, k, 1)
        for method, h in ((True, 1), (-1, 2), (4, 1), (VERLET, 0), (EULER, -1)):
            with self.assertRaises(ValueError):
                step(method, ((1,),), h)
        with self.assertRaises(ValueError):
            yoshida(0)


class CompositionTests(unittest.TestCase):
    def test_cubic_field_determinant_and_shadow(self):
        for h in (Q(1, 3), Q(3, 4), Q(2)):
            (a, b, c, d), shadow = yoshida(h)
            self.assertEqual(a, d)
            det = tuple(u-v for u, v in zip(cubic_product(a, d), cubic_product(b, c)))
            self.assertEqual(det, (1, 0, 0))
            self.assertEqual(shadow, (tuple(-x/h for x in c), (0, 0, 0),
                                      (0, 0, 0), tuple(x/h for x in b)))
            self.assertTrue(any(b[1:]))

    def test_fourth_order_by_exact_interpolation(self):
        # Each Verlet step has degree at most three in h. Interpolate the
        # entire map, including all cubic-field coordinates of each entry.
        # exp(h J) has coefficients I, J, -I/2!, -J/3!, I/4!, J/5!.
        for stages in (3, 9):
            samples = []
            for h in range(1, 3*stages + 2):
                if stages == 3:
                    t, _ = yoshida(h)
                else:
                    m, _, _ = step(RATIONAL_FOURTH, ((1,),), h)
                    t = tuple((x, 0, 0) for row in m for x in row)
                samples.append(tuple(x for entry in t for x in entry))
            coeffs = [series(column) for column in zip(*samples)]
            identity, generator = (1, 0, 0, 1), (0, 1, -1, 0)
            for power, (m, den) in enumerate(((identity, 1), (generator, 1),
                                              (identity, -2), (generator, -6),
                                              (identity, 24), (generator, 120))):
                expected = [q for v in m for q in (Q(v, den), 0, 0)]
                got = [row[power] for row in coeffs]
                if power == 5:
                    self.assertNotEqual(got, expected)
                    # The upper right term uses three drifts with one kick
                    # in each gap. For weights (a,b,a) this gives
                    # a^2 b (a+b)^2 / 4. For the nine stages, summing over
                    # triples of drifts gives 240 / (6^3 * 12^2).
                    leading = ([Q(-1, 36), Q(-1, 36), Q(-1, 48)] if stages == 3
                               else [Q(5, 648), 0, 0])
                    self.assertEqual(got[3:6], leading)
                else:
                    self.assertEqual(got, expected, (stages, power))
