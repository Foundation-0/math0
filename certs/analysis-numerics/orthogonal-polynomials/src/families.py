"""Classical recurrences and finite Favard certificates for probability measures."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, prod

ORDER = 13


@dataclass(frozen=True)
class Family:
    name: str
    a: Q = Q(0)
    b: Q = Q(0)

    def __post_init__(self):
        if self.name not in ("legendre", "chebyshev-t", "chebyshev-u", "hermite-h",
                             "hermite-he", "laguerre", "jacobi"):
            raise ValueError("unknown family")
        for field in ("a", "b"):
            value = getattr(self, field)
            if type(value) not in (Q, int):
                raise TypeError("parameters must be integers or fractions")
            object.__setattr__(self, field, Q(value))
        if self.name != "jacobi" and (self.a or self.b):
            raise ValueError("unexpected parameters")
        if self.name == "jacobi" and min(self.a, self.b) <= -1:
            raise ValueError("Jacobi exponents must exceed -1")


FAMILIES = {
    "legendre": Family("legendre"),
    "chebyshev-t": Family("chebyshev-t"),
    "chebyshev-u": Family("chebyshev-u"),
    "hermite-h": Family("hermite-h"),
    "hermite-he": Family("hermite-he"),
    "laguerre": Family("laguerre"),
    "jacobi-a": Family("jacobi", Q(1, 3), Q(2, 5)),
    "jacobi-b": Family("jacobi", Q(-3, 4), Q(-1, 4)),
    "jacobi-c": Family("jacobi", Q(3, 2), Q(-2, 3)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def strings(values):
    return [str(x) for x in values]


def row(values, length):
    """Read reduced rational strings. No exponents, underscores or whitespace."""
    require(type(values) is list and len(values) == length, "row size")
    result = []
    for value in values:
        require(type(value) is str and 0 < len(value) <= 512
                and all(c in "-/0123456789" for c in value), "rational syntax")
        try:
            number = Q(value)
        except (ValueError, ZeroDivisionError) as exc:
            raise ValueError("invalid rational") from exc
        require(str(number) == value, "unreduced rational")
        result.append(number)
    return result


def recurrence(f, n):
    """Return A, B, C for p[n+1] = (A*x+B)*p[n] - C*p[n-1]."""
    require(type(n) is int and n >= 0, "invalid recurrence index")
    if f.name == "legendre":
        return Q(2*n+1, n+1), Q(0), Q(n, n+1)
    if f.name in ("chebyshev-t", "chebyshev-u"):
        return Q(1 if n == 0 and f.name == "chebyshev-t" else 2), Q(0), Q(int(n > 0))
    if f.name in ("hermite-h", "hermite-he"):
        scale = Q(2 if f.name == "hermite-h" else 1)
        return scale, Q(0), scale*n
    if f.name == "laguerre":
        return Q(-1, n+1), Q(2*n+1, n+1), Q(n, n+1)
    require(f.name == "jacobi", "unknown family")
    a, b = f.a, f.b
    t = 2*n + a + b
    if n == 0:
        return (t+2)/2, (a-b)/2, Q(0)
    d = 2*(n+1)*(n+1+a+b)*t
    return ((t+1)*(t+2)*t/d, (t+1)*(a*a-b*b)/d, 2*(n+a)*(n+b)*(t+2)/d)


def moment(f, k):
    """Integrate x**k directly, independently of the recurrence."""
    require(type(k) is int and k >= 0, "invalid moment index")
    if f.name == "laguerre":
        return Q(factorial(k))
    if f.name == "jacobi":
        # (1+x)/2 has the beta distribution with parameters b+1 and a+1.
        u = Q(1)
        result = Q(0)
        for j in range(k+1):
            result += (-1)**(k-j) * comb(k, j) * 2**j * u
            u *= (f.b+j+1)/(f.a+f.b+j+2)
        return result
    if k % 2:
        return Q(0)
    m = k//2
    if f.name == "legendre":
        return Q(1, k+1)
    if f.name.startswith("chebyshev"):
        return Q(comb(k, m), 4**m * (m+1 if f.name == "chebyshev-u" else 1))
    require(f.name in ("hermite-h", "hermite-he"), "unknown family")
    return Q(factorial(k), factorial(m)*(4 if f.name == "hermite-h" else 2)**m)


def normalization(f, p):
    """Fix the otherwise free scale of a degree n orthogonal polynomial."""
    n = len(p)-1
    if f.name == "laguerre":
        return p[0] == 1
    if f.name.startswith("hermite"):
        return p[-1] == (2**n if f.name == "hermite-h" else 1)
    at_one = (n+1 if f.name == "chebyshev-u" else
              prod((f.a+j)/j for j in range(1, n+1)))
    return sum(p) == at_one


def walk_moments(diag, sub):
    """(J**k)[0,0] for a monic Jacobi matrix with unit superdiagonal."""
    size = len(diag)
    state = [Q(1)] + [Q(0)]*(size-1)
    values = []
    for _ in range(2*size-1):
        values.append(state[0])
        state = [diag[i]*state[i]
                 + (sub[i-1]*state[i-1] if i else 0)
                 + (state[i+1] if i+1 < size else 0) for i in range(size)]
    return values


@lru_cache(maxsize=None)
def basis(f, order=ORDER):
    """Construct the monic Jacobi coefficients and scaled basis by recurrence."""
    require(order >= 0, "negative order")
    ps = [(Q(1),)]
    norms, diag, sub = [Q(1)], [], []
    for n in range(order+1):
        a, b, c = recurrence(f, n)
        diag.append(-b/a)
        if n:
            sub.append(c*ps[-2][-1]/(a*ps[-1][-1]))
            norms.append(norms[-1]*sub[-1]*(ps[-1][-1]/ps[-2][-1])**2)
        if n < order:
            p = [Q(0)]*(n+2)
            for i, value in enumerate(ps[-1]):
                p[i] += b*value
                p[i+1] += a*value
            if n:
                for i, value in enumerate(ps[-2]):
                    p[i] -= c*value
            ps.append(tuple(p))
    return tuple(ps), tuple(norms), tuple(diag), tuple(sub)


def family_record(key):
    f = FAMILIES[key]
    ps, norms, diag, sub = basis(f)
    pivots = [h/p[-1]**2 for p, h in zip(ps, norms)]
    return {
        "kind": "family", "id": key, "order": ORDER,
        "parameters": strings([f.a, f.b]) if f.name == "jacobi" else [],
        "recurrence": [strings(recurrence(f, k)) for k in range(ORDER+1)],
        "polynomials": [strings(p) for p in ps],
        "norms": strings(norms),
        "gram": [strings(h if i == j else 0 for j in range(ORDER+1))
                 for i, h in enumerate(norms)],
        "diagonal": strings(diag), "subdiagonal": strings(sub),
        "moments": strings(walk_moments(diag, sub)),
        "pivots": strings(pivots),
        "minors": strings(prod(pivots[:k+1]) for k in range(ORDER+1)),
    }


def ldlt(moments, size):
    """Exact no-pivot Hankel factorization, retaining signed pivots."""
    require(type(size) is int and size > 0 and len(moments) >= 2*size-1, "Hankel size")
    require(all(type(x) in (Q, int) for x in moments), "expected rational moments")
    moments = tuple(map(Q, moments))
    lower = [[Q(int(i == j)) for j in range(size)] for i in range(size)]
    pivots = []
    for i in range(size):
        for j in range(i+1):
            residual = moments[i+j] - sum(lower[i][k]*pivots[k]*lower[j][k]
                                          for k in range(j))
            if i == j:
                require(residual != 0, "singular leading minor")
                pivots.append(residual)
            else:
                lower[i][j] = residual/pivots[j]
    return lower, pivots


def verify_family(r):
    """Check every coefficient against the integral, including the last diagonal."""
    key = r["id"]
    f = FAMILIES[key]
    m = ORDER+1
    require(r["order"] == ORDER and r["parameters"] ==
            (strings([f.a, f.b]) if f.name == "jacobi" else []), "family parameters")
    mu = [moment(f, k) for k in range(2*m)]
    require(r["moments"] == strings(mu[:-1]), "analytic moments")
    require(all(len(r[field]) == m for field in ("polynomials", "recurrence", "gram")),
            "family dimensions")
    ps = [row(v, i+1) for i, v in enumerate(r["polynomials"])]
    norms = row(r["norms"], m)
    diag, sub = row(r["diagonal"], m), row(r["subdiagonal"], m-1)
    require(walk_moments(diag, sub) == mu[:-1], "Jacobi moments")
    _, pivots = ldlt(mu, m)
    require(r["pivots"] == strings(pivots), "Hankel pivots")
    determinant = Q(1)
    minors = []
    for i, p in enumerate(ps):
        require(p[-1] and normalization(f, p), "polynomial normalization")
        # Projections of p on 1,x,...,x^m from the integrated moments.
        projections = [sum(v*mu[j+k] for k, v in enumerate(p)) for j in range(m+1)]
        gram = [sum(v*projections[k] for k, v in enumerate(q)) for q in ps]
        require(strings(gram) == r["gram"][i], "Gram row")
        require(gram == [norms[i] if i == j else 0 for j in range(m)], "orthogonality")
        require(pivots[i] > 0 and norms[i] == pivots[i]*p[-1]**2, "monic norm")
        determinant *= pivots[i]
        minors.append(determinant)
        require(diag[i]*norms[i] == sum(v*projections[k+1] for k, v in enumerate(p)),
                "multiplication diagonal")
        a, b, c = row(r["recurrence"][i], 3)
        require((a, b, c) == recurrence(f, i) and a and -b/a == diag[i], "recurrence")
        if i:
            require(sub[i-1] == pivots[i]/pivots[i-1] == c*ps[i-1][-1]/(a*p[-1])
                    and sub[i-1] > 0, "Favard coefficient")
        prev = ps[i-1] if i else []
        following = []
        for k in range(i+2):
            value = (a*p[k-1] if k else 0) + (b*p[k] if k <= i else 0)
            following.append(value - (c*prev[k] if k < i else 0))
        if i+1 < m:
            require(following == ps[i+1], "recurrence residual")
        else:
            # The last row determines the next polynomial beyond the Gram block.
            require(normalization(f, following), "terminal normalization")
            for j in range(m):
                require(sum(v*mu[j+k] for k, v in enumerate(following)) == 0,
                        "terminal projection")
    require(strings(minors) == r["minors"], "Hankel determinants")


def obstruction():
    return {"kind": "obstruction", "id": "signed", "atoms": [["0", "2"], ["1", "-1"]],
            "moments": ["1", "-1", "-1"], "pivots": ["1", "-2"], "det": "-2",
            "polynomial": ["1", "1"], "norm": "-2"}


def verify_obstruction(r):
    require(r["atoms"] == [["0", "2"], ["1", "-1"]], "signed measure")
    atoms = [row(v, 2) for v in r["atoms"]]
    mu = [sum(w*x**i for x, w in atoms) for i in range(3)]
    _, d = ldlt(mu, 2)
    p = row(r["polynomial"], 2)
    h = sum(w*(p[1]*x+p[0])**2 for x, w in atoms)
    require(r["moments"] == strings(mu) and r["pivots"] == strings(d)
            and r["det"] == str(prod(d)) and d[0] > 0 > d[1], "indefinite Hankel")
    require(p[1] == 1 and mu[0]*p[0]+mu[1] == 0 and r["norm"] == str(h)
            and h == d[1] < 0, "negative square")
