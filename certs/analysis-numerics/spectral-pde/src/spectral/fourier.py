"""Heat flow on the span of exp(i k x), |k| <= K, on [0, 2π)."""

from fractions import Fraction as Q
import re

_K = 4
_CASES = {
    "fourier-inside": Q(1, 16),
    "fourier-edge": Q(1, 8),
    "fourier-beyond": Q(63, 500),
}
CASE_IDS = tuple(_CASES)


def heat_symbols(cutoff, dt):
    """Return forward Euler and Crank–Nicolson gains, from -K to K."""
    if type(cutoff) is not int or cutoff <= 0 or type(dt) not in (int, Q) or dt <= 0:
        raise ValueError("positive integer cutoff and positive rational step required")
    rates = [Q(dt) * k * k for k in range(-cutoff, cutoff + 1)]
    return [1 - r for r in rates], [(2 - r) / (2 + r) for r in rates]


def records():
    for name, dt in _CASES.items():
        explicit, cn = heat_symbols(_K, dt)
        bounded = max(map(abs, explicit)) <= 1
        yield dict(id=name, cutoff=_K, dt=str(dt), stable=bounded,
                   explicit=list(map(str, explicit)), cn=list(map(str, cn)),
                   threshold=str(Q(2, _K**2)),
                   witness=[] if bounded else [_K, str(explicit[-1]**2)])


def _read(vector):
    if type(vector) is not list or len(vector) != 2*_K + 1:
        raise ValueError("wrong number of Fourier modes")
    for s in vector:
        if type(s) is not str or len(s) > 32 or not re.fullmatch(r"-?[0-9]+(?:/[1-9][0-9]*)?", s):
            raise ValueError("malformed Fourier gain")
        a = Q(s)
        if str(a) != s:
            raise ValueError("unreduced Fourier gain")
        yield a


def verify(record):
    """Check the step equations in every retained mode and the sharp cutoff."""
    fields = {"id", "cutoff", "dt", "stable", "explicit", "cn", "threshold", "witness"}
    if (type(record) is not dict or record.keys() != fields or type(record["id"]) is not str
            or record["id"] not in _CASES):
        raise ValueError("unknown Fourier case")
    dt = _CASES[record["id"]]
    if (type(record["cutoff"]) is not int or record["cutoff"] != _K
            or record["dt"] != str(dt) or record["threshold"] != str(Q(2, _K**2))):
        raise ValueError("wrong spectral problem")
    stable = dt * _K**2 <= 2
    if record["stable"] is not stable:
        raise ValueError("wrong explicit stability verdict")
    explicit, cn = list(_read(record["explicit"])), list(_read(record["cn"]))
    for k, a, b in zip(range(-_K, _K + 1), explicit, cn):
        rate = dt * k**2
        if (a - 1 != -rate or 2*(b - 1) != -rate*(1 + b)
                or b*b > 1 or (stable and a*a > 1)):
            raise ValueError("invalid modal equation or gain")
    witness = record["witness"]
    if stable:
        if witness != []:
            raise ValueError("spurious obstruction")
    elif (witness != [_K, str(explicit[-1]**2)] or type(witness[0]) is not int
          or explicit[-1]**2 <= 1):
        raise ValueError("missing growing Fourier mode")
