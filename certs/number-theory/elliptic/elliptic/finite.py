"""Point counts by Euler's criterion and by independent subgroup certificates."""

from math import isqrt

from .models import CURVES, invariants, require


def _character_count(a, p):
    a1, a2, a3, a4, a6 = a
    total = p + 1
    for x in range(p):
        rhs = x**3 + a2*x*x + a4*x + a6
        discriminant = (a1*x + a3)**2 + 4*rhs
        symbol = pow(discriminant, (p-1)//2, p)
        total += -1 if symbol == p-1 else symbol
    return total


def _prime_factors(n):
    for ell in range(2, isqrt(n) + 1):
        if n % ell == 0:
            yield ell
            while n % ell == 0:
                n //= ell
    if n > 1:
        yield n


class _Group:
    """Affine generalized Weierstrass law, with None for the identity."""

    def __init__(self, a, p):
        self.a = a
        self.p = p
        self.upper = p + 1 + isqrt(4*p)

    def representatives(self):
        """Lexicographically first member of each pair {R, -R}."""
        a1, a2, a3, a4, a6 = self.a
        p = self.p
        tables = {}
        for x in range(p):
            b = (a1*x + a3) % p
            if b not in tables:
                table = {}
                for y in range(p):
                    table.setdefault(y*(y+b) % p, y)
                tables[b] = table
            rhs = ((x+a2)*x*x + a4*x + a6) % p
            if rhs in tables[b]:
                yield x, tables[b][rhs]

    def add(self, left, right):
        if left is None:
            return right
        if right is None:
            return left
        a1, a2, a3, a4, _ = self.a
        p = self.p
        x, y = left
        u, v = right
        if x == u:
            if (y + v + a1*x + a3) % p == 0:
                return None
            slope = (3*x*x + 2*a2*x + a4 - a1*y) * pow(2*y+a1*x+a3, -1, p)
        else:
            slope = (v-y) * pow(u-x, -1, p)
        slope %= p
        X = (slope*slope + a1*slope - a2 - x - u) % p
        return X, (slope*(x-X) - y - a1*X - a3) % p

    def mul(self, k, point):
        result = None
        for bit in bin(k)[2:]:
            result = self.add(result, result)
            if bit == '1':
                result = self.add(result, point)
        return result

    def order(self, point):
        """First collision [i*m]R = [j]R in order of increasing i*m-j."""
        m = isqrt(self.upper) + 1
        baby = {}
        step = None
        for j in range(m):
            if j and step is None:
                return j
            baby[step] = j
            step = self.add(step, point)
        giant = step
        for i in range(1, m + 1):
            if giant in baby:
                return i*m - baby[giant]
            giant = self.add(giant, step)
        raise ValueError("point order exceeds search interval")

    def check_order(self, point, k):
        if point is not None:
            x, y = point
            a1, a2, a3, a4, a6 = self.a
            require((y*y + a1*x*y + a3*y - x**3 - a2*x*x - a4*x - a6) % self.p == 0,
                    "generator off curve")
        require(self.mul(k, point) is None, "order does not annihilate generator")
        for ell in _prime_factors(k):
            require(self.mul(k//ell, point) is not None, "order is not minimal")

    def disjoint(self, P, n, Q, d):
        """Two cyclic subgroups, d | n. Check the lines at each prime of d."""
        for ell in _prime_factors(d):
            A = self.mul(n//ell, P)
            B = self.mul(d//ell, Q)
            R = None
            for _ in range(ell):
                if R == B:
                    return False
                R = self.add(R, A)
        return True

    def basis(self):
        candidates = []
        for R in self.representatives():
            k = self.order(R)
            if 2*k > self.upper:
                return R, k, None, 1
            candidates.append((R, k))
        P, n = max(candidates, key=lambda pair: pair[1])
        for Q, d in sorted(candidates, key=lambda pair: -pair[1]):
            if n % d == 0 and self.disjoint(P, n, Q, d):
                return P, n, Q, d
        return P, n, None, 1

    def certify(self):
        P, n, Q, d = self.basis()
        require(n % d == 0 and (self.p-1) % d == 0, "invariant factors")
        self.check_order(P, n)
        self.check_order(Q, d)
        require(self.disjoint(P, n, Q, d), "dependent generators")
        size = d*n
        require(size <= self.upper, "subgroup exceeds Hasse bound")
        require(self.mul(size, P) is None and self.mul(size, Q) is None,
                "group order does not kill basis")
        if 2*size <= self.upper:
            # At small primes a proper subgroup may fit the Hasse interval.
            span = {self.add(self.mul(i, P), self.mul(j, Q))
                    for i in range(n) for j in range(d)}
            require(len(span) == size and all(R in span for R in self.representatives()),
                    "incomplete group basis")
        return size, d, n, *P, *(Q if Q is not None else (-1, -1))


def _cm(a, inv, p, trace):
    if inv.c6 == 0:
        require((trace == 0) == (p % 4 == 3), "Gaussian splitting")
    if inv.c4 == 0:
        require((trace == 0) == (p % 3 == 2), "Eisenstein splitting")
    if trace and a in ((0, 0, 0, -1, 0), (0, 0, 0, 0, 1)):
        D = 1 if a[3] == -1 else 3
        for v in range(1, isqrt(p//D) + 1):
            w = p - D*v*v
            u = isqrt(w)
            if u*u != w or (D == 1 and u % 2 == 0):
                continue
            if (D == 1 and (u+v) % 4 != 1) or (D == 3 and u % 3 != 1):
                u = -u
            require(trace == 2*u, "signed CM trace")
            return u, v
        raise ValueError("missing CM norm")
    return 0, 0


def rows():
    for name, a in CURVES.items():
        inv = invariants(a)
        for p in range(5, 200, 2):
            if any(p % k == 0 for k in range(3, isqrt(p)+1, 2)) or inv.delta % p == 0:
                continue
            count = _character_count(a, p)
            size, *basis = _Group(a, p).certify()
            require(size == count, "character sum and group order disagree")
            trace = p + 1 - count
            require(trace*trace <= 4*p, "Hasse inequality")
            supersingular = int(trace % p == 0)
            anomalous = int(trace == 1)
            require(supersingular == (trace == 0), "supersingular trace")
            require(anomalous == (size == p), "anomalous order")
            u, v = _cm(a, inv, p, trace)
            fields = (name, p, size, trace, supersingular, anomalous, *basis, u, v)
            yield "finite " + " ".join(map(str, fields))
