"""Check every native input/output lane with unbounded arithmetic."""

from fractions import Fraction
import json

from inertia import signature


def _inputs():
    """Reconstruct the input stream even when checking without a compiler."""
    for n in range(1, 13):
        state = n
        for lane in range(256):
            samples = []
            for _ in range(5*n + 7):
                state = (1664525 * state + 1013904223) % 2**32
                samples.append(state // 256)
            a, b = samples[0] % 7 - 1, samples[1] % 2 + 1
            p = [x % 2 + 1 for x in samples[2:n+3]]
            q = [x % 5 - 2 for x in samples[n+3:3*n+3:2]]
            w = [x % 2 + 1 for x in samples[n+4:3*n+3:2]]
            u = [x % 15 - 7 for x in samples[3*n+3::2]]
            v = [x % 15 - 7 for x in samples[3*n+4::2]]
            if lane < 2:
                a, b = (2, 1) if lane == 0 else (-1, 2)
                p, q, w = [b]*(n+1), [2*lane]*n, [b]*n
            if lane % 4:
                factor = (None, 0, 1, -1)[lane % 4]
                for z in (u, v):
                    z[0], z[-1] = factor*z[1], factor*z[-2]
            yield dict(n=n, a=a, b=b, p=p, q=q, w=w, u=u, v=v)
    for m in range(6):
        for b in range(1, 16):
            for a in range(-8, 9):
                yield dict(m=m, a=a, b=b)
        yield dict(m=m, a=8, b=16)


def _determinant(a, k):
    """Bareiss elimination with row swaps, independent of the continuant."""
    t = [v[:k] for v in a[:k]]
    previous = sign = 1
    for i in range(k - 1):
        if not t[i][i]:
            j = next((r for r in range(i + 1, k) if t[r][i]), None)
            if j is None:
                return 0
            t[i], t[j] = t[j], t[i]
            sign = -sign
        pivot = t[i][i]
        for j in range(i + 1, k):
            for r in range(i + 1, k):
                num = pivot * t[j][r] - t[i][r] * t[j][i]
                t[j][r], rem = divmod(num, previous)
                if rem:
                    raise ValueError("nonexact Bareiss division")
        previous = pivot
    return sign * t[-1][-1]


def _spectral(row, n):
    p, q, w, u, v = (row[k] for k in ("p", "q", "w", "u", "v"))
    a, b = row["a"], row["b"]
    t = [[0] * n for _ in range(n)]
    for i in range(n):
        t[i][i] = b * (p[i] + q[i] + p[i + 1]) - a * w[i]
        if i:
            t[i][i - 1] = t[i - 1][i] = -b * p[i]
    minors = [_determinant(t, k) for k in range(1, n + 1)]
    neg, null, _ = signature(p, q, w, (0, 0), Fraction(a, b))
    if (row["D"] != minors or row["count"] != neg or null != int(not minors[-1])):
        raise ValueError("native determinant or inertia mismatch")
    flux = p[-1] * (u[-2] * v[-1] - u[-1] * v[-2]) - p[0] * (u[0] * v[1] - u[1] * v[0])
    if row["green"] != flux or row["residual"] != 0:
        raise ValueError("native Green identity mismatch")


def _rayleigh(m):
    """P and Q from F_{j+1} = (j+1) F_j/x - F'_j, z = 1/x."""
    p, q = [1], [0]
    for j in range(m):
        r, s = q + [0], [-v for v in p] + [0]
        for i in range(j + 1):
            r[i + 1] += (j + 1 + i) * p[i]
            s[i + 1] += (j + 1 + i) * q[i]
        p, q = r, s
    return p, q


def _spherical(row, m):
    a, b = row["a"], row["b"]
    if row["m"] != m or b <= 0:
        raise ValueError("bad spherical input")
    for name, coeffs in zip(("P", "Q"), _rayleigh(m), strict=True):
        terms = [v * a**i * b**(m-i) for i, v in enumerate(coeffs)]
        deriv = -a * sum(i * v for i, v in enumerate(terms))
        if row[name] != sum(terms) or row["d" + name] != deriv:
            raise ValueError("native polynomial or derivative mismatch")
    if row["W"] != (-1)**(m+1) * b**(2*m+1):
        raise ValueError("native Wronskian mismatch")


def _parse(line):
    row = json.loads(line)
    if not isinstance(row, dict) or any(
        type(v) is not int for item in row.values()
        for v in (item if isinstance(item, list) else [item])
    ):
        raise ValueError("expected an integer fixture")
    return row


def verify(payload):
    lines = payload.splitlines(keepends=True)
    if len(lines) != 18 * 256:
        raise ValueError("wrong native batch size")
    for inputs, line in zip(_inputs(), lines, strict=True):
        row = _parse(line)
        outputs = ("D", "count", "green", "residual") if "n" in inputs else ("P", "Q", "dP", "dQ", "W")
        if list(row) != [*inputs, *outputs] or any(row[k] != v for k, v in inputs.items()):
            raise ValueError("native schema or input stream mismatch")
        if line != (json.dumps(row, separators=(",", ":")) + "\n").encode("ascii"):
            raise ValueError("noncanonical native record")
        if "n" in inputs:
            _spectral(row, inputs["n"])
        else:
            _spherical(row, inputs["m"])
    return len(lines)


def mutations(payload):
    lines = payload.splitlines()
    killed = 0
    for index, check, fields in (
        (11 * 256, lambda r: _spectral(r, 12), ("D", "count", "green", "residual")),
        (17 * 256, lambda r: _spherical(r, 5), ("P", "Q", "dP", "dQ", "W")),
    ):
        for key in fields:
            row = _parse(lines[index])
            if key == "D":
                row[key][4] ^= 1
            else:
                row[key] ^= 1
            try:
                check(row)
            except ValueError:
                killed += 1
            else:
                raise ValueError(f"undetected {key} bit flip")
    lines[0], lines[1] = lines[1], lines[0]
    try:
        verify(b"\n".join(lines) + b"\n")
    except ValueError:
        return killed + 1
    raise ValueError("undetected native lane exchange")
