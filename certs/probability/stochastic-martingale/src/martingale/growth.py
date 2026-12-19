"""Rational certificates for even-money binary log growth."""

from fractions import Fraction


def _rational(value):
    if type(value) not in (int, Fraction):
        raise ValueError("expected an integer or Fraction")
    return Fraction(value)


def _parameters(p, bet):
    p, bet = _rational(p), _rational(bet)
    if not Fraction(1, 2) < p < 1 or not 0 <= bet < 1:
        raise ValueError("require 1/2 < p < 1 and 0 <= bet < 1")
    return p, bet


def _unit_log(x, terms):
    """Bound log(x) on [1,2] by the odd series for twice atanh(z)."""
    z = (x - 1) / (x + 1)
    ratio = z * z
    power, lower = z, Fraction(0)
    for k in range(terms):
        lower += 2 * power / (2 * k + 1)
        power *= ratio
    # Bound all remaining denominators by the first omitted denominator.
    tail = 2 * power / ((2 * terms + 1) * (1 - ratio))
    return lower, lower + tail


def log_bounds(x, terms=12):
    """Enclose the natural logarithm using rational polynomial bounds."""
    x = _rational(x)
    if x <= 0 or type(terms) is not int or terms < 1:
        raise ValueError("require a positive argument and a positive term count")
    if x < 1:
        lo, hi = log_bounds(1 / x, terms)
        return -hi, -lo
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    if x < 1 << exponent:
        exponent -= 1
    lo, hi = _unit_log(x / (1 << exponent), terms)
    if exponent:
        lo2, hi2 = _unit_log(Fraction(2), terms)
        lo += exponent * lo2
        hi += exponent * hi2
    return lo, hi


def growth_bounds(p, bet, terms=12):
    """Enclose p log(1+bet) + (1-p) log(1-bet) in nats per trial."""
    p, bet = _parameters(p, bet)
    win_lo, win_hi = log_bounds(1 + bet, terms)
    lose_lo, lose_hi = log_bounds(1 - bet, terms)
    return p * win_lo + (1 - p) * lose_lo, p * win_hi + (1 - p) * lose_hi


def growth_sign(p, bet):
    """Return the exact growth sign, including the limit from below at one.

    For p=m/n, exponentiating n times the growth gives the polynomial
    (1+bet)^m (1-bet)^(n-m). Compare it with one by clearing denominators.
    """
    bet = _rational(bet)
    p, _ = _parameters(p, 0)
    if not 0 <= bet <= 1:
        raise ValueError("bet must be in [0,1]")
    if bet == 0:
        return 0
    if bet == 1:
        return -1
    m, n = p.numerator, p.denominator
    b, d = bet.numerator, bet.denominator
    if n * (d.bit_length() + 1) <= 65536:
        return 1 if (d + b) ** m * (d - b) ** (n - m) > d**n else -1

    # Avoid enormous powers for high-denominator probabilities. Both d+b
    # and d-b are coprime to d>1, so equality is impossible. The enclosures
    # converge and must eventually exclude zero.
    terms = 12
    while True:
        lo, hi = growth_bounds(p, bet, terms)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        terms *= 2


def zero_bracket(p, bits=32):
    """Isolate the unique positive zero by exact bisection to width <= 2^-bits.

    Strict concavity gives positive growth at the interior optimum. Growth
    decreases thereafter to minus infinity. For example, p=2/3 reduces the
    equation to f(1-f-f^2)=0, giving the positive root (sqrt(5)-1)/2.
    """
    p, _ = _parameters(p, 0)
    if type(bits) is not int or bits < 1:
        raise ValueError("bits must be a positive integer")
    lo, hi = 2 * p - 1, Fraction(1)
    for _ in range(bits):
        mid = (lo + hi) / 2
        if growth_sign(p, mid) > 0:
            lo = mid
        else:
            hi = mid
    return lo, hi


def derivatives(p, bet):
    """Return g' and g''. Strict negativity of both terms of g'' gives concavity."""
    p, bet = _parameters(p, bet)
    first = (2 * p - 1 - bet) / (1 - bet * bet)
    second = -p / (1 + bet) ** 2 - (1 - p) / (1 - bet) ** 2
    return first, second


def kelly(p, bet, bits=32):
    """Certify the optimum, a strict growth gap for an overbet and the second zero.

    For s=2p-1 and u in [s,bet], -g'(u)=(u-s)/(1-u^2) >= (u-s)/(1-s^2).
    Its integral supplies a strictly positive gap even for bets so close to
    the optimum that the finite log enclosures overlap.
    """
    p, bet = _parameters(p, bet)
    star = 2 * p - 1
    if bet <= star:
        raise ValueError("require an overbet above 2p-1")
    slope, curvature = derivatives(p, star)
    if slope or curvature >= 0 or derivatives(p, bet)[0] >= 0:
        raise ArithmeticError("failed concavity check")
    opt_lo, opt_hi = growth_bounds(p, star)
    bet_lo, bet_hi = growth_bounds(p, bet)
    gap = (bet - star) ** 2 / (2 * (1 - star * star))
    if gap <= 0 or opt_hi - bet_lo < gap:
        raise ArithmeticError("growth gap inconsistent with log bounds")
    lo, hi = zero_bracket(p, bits)
    return {
        "star": star,
        "opt_lower": opt_lo,
        "opt_upper": opt_hi,
        "bet_lower": bet_lo,
        "bet_upper": bet_hi,
        "gap_lower": gap,
        "zero_lo": lo,
        "zero_hi": hi,
    }
