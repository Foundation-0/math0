"""Recover a rational square by Newton iteration on the autocorrelation map."""


def correlations(q):
    return [sum(u * v for u, v in zip(q, q[j:])) for j in range(len(q))]


def recover(a):
    n = len(a)
    bits = 98
    one = 1 << bits
    q = [one] + [0] * (n - 1)
    target = [(v << (2 * bits)) // a[0] // (1 if not k else 2) for k, v in enumerate(a)]
    target[0] += one**2 // (10**11)
    best = None
    for it in range(40):
        h = correlations(q)
        err = [b - v for b, v in zip(target, h)]
        error = sum(map(abs, err))
        if best is None or error < best[0]:
            best = error, q
        if error < one**2 >> 75:
            break
        # Jacobian of h_k = sum q_i q_(i+k).
        rows = [
            [(q[j - k] if j >= k else 0) + (q[j + k] if j + k < n else 0) for j in range(n)]
            + [err[k] >> bits]
            for k in range(n)
        ]
        for k in range(n):
            p = max(range(k, n), key=lambda i: abs(rows[i][k]))
            rows[k], rows[p] = rows[p], rows[k]
            lead = rows[k][k]
            r = rows[k][k + 1 :]
            for j in range(k + 1, n):
                u = rows[j]
                v = (u[k] << bits) // lead
                if v:
                    u[k + 1 :] = [z - ((v * w) >> bits) for z, w in zip(u[k + 1 :], r)]
        dx = [0] * n
        for k in reversed(range(n)):
            u = rows[k]
            dx[k] = ((u[-1] << bits) - sum(v * w for v, w in zip(dx[k + 1 :], u[k + 1 :]))) // u[k]
        q = [u + v for u, v in zip(q, dx)]
    error, q = best
    if error > one**2 // 10**9:
        raise ValueError(("spectral error", error * 10**12 // one**2))
    # Repair any negative lags lost in rounding with a second square.
    h = correlations(q)
    g = max(1, 1 + max(-v // (n - k) for k, v in enumerate(h)))
    return [(1, q), (g, [1] * n)]
