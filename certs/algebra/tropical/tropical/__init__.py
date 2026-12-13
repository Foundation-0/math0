"""Exact proof construction and verification for tropical optimization."""

from .io import Reader, encode, require


def verify(text):
    """Check one complete canonical certificate, raising ValueError on failure."""
    r = Reader(text)
    op = r.token()
    if op in ("GRAPH", "ASSIGN"):
        from .opt import verify_assignment, verify_spectral
        (verify_spectral if op == "GRAPH" else verify_assignment)(r)
    elif op in ("NEWTON", "RELU"):
        from .geometry import verify_newton, verify_relu
        (verify_newton if op == "NEWTON" else verify_relu)(r)
    else:
        raise ValueError("unknown operator")
    r.finish()


def prove(text):
    """Read the instance prefix alone, construct the proof and check it."""
    r = Reader(text)
    op = r.token()
    if op == "GRAPH":
        from .opt import spectral
        mode = r.token()
        n = r.integer(1, 64)
        m = r.integer(0, n * n)
        edges = [(r.integer(0, n - 1), r.integer(0, n - 1), r.q())
                 for _ in range(m)]
        require(edges == sorted(edges), "edges must be sorted")
        r.finish()
        tokens = spectral(n, edges, mode)
    elif op == "ASSIGN":
        from .opt import assignment
        n = r.integer(1, 32)
        matrix = [[r.q() for _ in range(n)] for _ in range(n)]
        r.finish()
        tokens = assignment(matrix)
    elif op == "NEWTON":
        from .geometry import newton
        d = r.integer(2, 3)
        m = r.integer(d + 1, 20)
        terms = [(*(r.integer(0, 1000000) for _ in range(d)), r.q())
                 for _ in range(m)]
        r.finish()
        tokens = newton(terms)
    elif op == "RELU":
        from .geometry import relu
        units = [tuple(r.q() for _ in range(4)) for _ in range(r.integer(1, 10))]
        r.finish()
        tokens = relu(units)
    else:
        raise ValueError("unknown operator")
    proof = encode(tokens)
    require(proof.startswith(text[:-1] + " "), "instance mismatch")
    verify(proof)
    return proof
