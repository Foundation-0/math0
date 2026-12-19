"""Fair walks stopped at two barriers and a counterexample to unbounded stopping."""

from fractions import Fraction


def _barriers(a, n):
    if type(a) is not int or type(n) is not int or not 0 <= a <= n or n < 1:
        raise ValueError("require integer barriers and 0 <= a <= n with n >= 1")


def stopped_walk(a, n, steps):
    """Count paths stopped at time min(tau, steps), including barrier starts.

    State counts use a common denominator 2^t. The stopped clock advances
    once per live path, then each path has two equally weighted extensions.
    """
    _barriers(a, n)
    if type(steps) is not int or steps < 0:
        raise ValueError("steps must be a nonnegative integer")
    counts = {a: 1}
    elapsed = 0
    total, position, square = 1, a, a * a
    for _ in range(steps):
        live = total - counts.get(0, 0) - counts.get(n, 0)
        elapsed = 2 * (elapsed + live)
        updated = {}
        for state, count in counts.items():
            if state == 0 or state == n:
                updated[state] = updated.get(state, 0) + 2 * count
            else:
                for child in (state - 1, state + 1):
                    updated[child] = updated.get(child, 0) + count
        counts = updated
        total *= 2
        position = sum(i * mass for i, mass in counts.items())
        square = sum(i * i * mass for i, mass in counts.items())
        if sum(counts.values()) != total or position != a * total:
            raise ArithmeticError("failed mass or stopped first moment check")
        if square - elapsed != a * a * total:
            raise ArithmeticError("failed stopped quadratic martingale check")
    hit = Fraction(counts.get(n, 0), total)
    ruined = Fraction(counts.get(0, 0), total)
    return {
        "hit": hit,
        "ruined": ruined,
        "alive": 1 - hit - ruined,
        "duration": Fraction(elapsed, total),
        "position": Fraction(position, total),
        "square": Fraction(square, total),
    }


def ruin(a, n):
    """Certify upper hitting probability and mean time to either barrier.

    A block of n consecutive up steps ensures absorption from any interior
    state. Thus P(tau > kn) <= block_tail^k and E[tau] <= n/(1-block_tail).
    Bounded stopped positions and the integrable clock allow passage to the
    limit in E[S]=a and E[S^2-clock]=a^2. Since S ends at 0 or n, the two
    equations determine the answer. Check it against the first-step system
    by propagating from the lower barrier and checking the upper boundary.
    """
    _barriers(a, n)
    block_tail = 1 - Fraction(1, 1 << n)
    hit = Fraction(a, n)
    duration = n * n * hit - a * a

    # Scale hit probabilities by n. The harmonic and mean-time equations
    # give second differences 0 and -2 respectively. The two endpoint
    # conditions make each solution unique, since differences are affine.
    prev_h, h = 0, 1
    prev_d, d = 0, n - 1
    if a == 0 and (hit or duration):
        raise ArithmeticError("invalid lower barrier conditions")
    for state in range(1, n + 1):
        if state == a and (h != n * hit or d != duration):
            raise ArithmeticError("first-step equations disagree with stopping")
        if state == n:
            if h != n or d != 0:
                raise ArithmeticError("invalid upper barrier conditions")
            break
        prev_h, h = h, 2 * h - prev_h
        prev_d, d = d, 2 * d - prev_d - 2
    return {"hit": hit, "duration": duration, "block_tail": block_tail}


def doubling(steps):
    """Certify fair stopped gains and the obstruction to uniform integrability.

    Stop after the first heads or after steps tosses. On the sole all-tails
    prefix the stakes 1,2,4,... sum to 2^steps-1. On every other prefix the
    first win covers all past losses plus one. The probability of no win
    tends to zero, so the limit equals one almost surely. For any cutoff
    K >= 1 and 2^steps-1 > K, E[|gain| 1_{|gain|>K}] equals tail_mass.
    This tends to one, which rules out uniform integrability.
    """
    if type(steps) is not int or steps < 1:
        raise ValueError("steps must be a positive integer")
    paths = 1 << steps
    loss = Fraction(1 - paths)
    loss_prob = Fraction(1, paths)
    win_prob = 1 - loss_prob
    mean = win_prob + loss * loss_prob
    if mean:
        raise ArithmeticError("doubling must have zero truncated expectation")
    return {
        "loss": loss,
        "loss_prob": loss_prob,
        "win_prob": win_prob,
        "mean": mean,
        "tail_mass": abs(loss) * loss_prob,
    }
