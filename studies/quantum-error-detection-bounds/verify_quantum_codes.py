"""Exact rational certificate checker. No solver, compiled data, environment or network inputs."""
import ast
import hashlib
import json
import math
from fractions import Fraction as F


ROOT = __file__.rpartition("/")[0] or "."
# Public theorem statements only. K is the first excluded dimension.
TARGETS = {
    "detect09": ("moment", 9, 109, 2, 2),
    "detect11": ("shell", 11, 450, 2, 2),
    "detect13": ("moment", 13, 1836, 2, 2),
    "detect15": ("moment", 15, 7454, 2, 2),
    "detect17": ("moment", 17, 30160, 2, 2),
    "detect19": ("moment", 19, 121738, 2, 2),
    "detect21": ("moment", 21, 490512, 2, 2),
    "detect23": ("moment", 23, 1973834, 2, 2),
    "detect25": ("moment", 25, 7934975, 2, 2),
    "code05": ("linear", 5, 7, 2, 2),
    "code10": ("linear", 10, 25, 3, 2),
    "ame04": ("swap", 4, 1, 3, 2),
    "ame08": ("swap", 8, 1, 5, 3),
    "ame12": ("swap", 12, 1, 7, 4),
}


class Invalid(ValueError):
    pass


def need(ok, why):
    if not ok:
        raise Invalid(why)


def audit():
    with open(__file__, encoding="utf8") as src:
        tree = ast.parse(src.read())
    modules = set()
    for node in ast.walk(tree):
        need(not isinstance(node, (ast.Div, ast.Assert)), "forbidden operation")
        if isinstance(node, ast.Constant):
            need(type(node.value) in (int, bool, str, bytes, type(None)), "numeric literal")
        if isinstance(node, ast.Import):
            modules.update(alias.name for alias in node.names)
        if isinstance(node, ast.ImportFrom):
            need(node.module == "fractions" and node.level == 0 and
                 [x.name for x in node.names] == ["Fraction"], "import")
        if isinstance(node, ast.Name):
            need(node.id not in ("float", "complex", "eval", "exec", "__import__"), "name")
    need(modules == {"ast", "math", "json", "hashlib"}, "import set")


def pairs(items):
    obj = {}
    for k, v in items:
        need(k not in obj, "duplicate JSON key")
        obj[k] = v
    return obj


def bad_number(_):
    raise Invalid("noninteger JSON number")


def fields(obj, keys):
    need(type(obj) is dict and obj.keys() == set(keys), "schema")


def array(obj, length):
    need(type(obj) is list and len(obj) == length, "array length")
    return obj


def integer(x):
    need(type(x) is int, "integer required")
    return x


def rational(obj):
    a, b = map(integer, array(obj, 2))
    need(b > 0 and math.gcd(a, b) == 1, "noncanonical rational")
    return F(a, b)


def psd(matrix):
    """Symmetric elimination, including singular faces."""
    n = len(matrix)
    need(n > 0 and all(len(r) == n for r in matrix), "square")
    a = [[F(x) for x in row] for row in matrix]
    need(a == [list(row) for row in zip(*a)], "asymmetric Gram")
    for k in range(n):
        pivot = a[k][k]
        need(pivot >= 0, "negative pivot")
        if not pivot:
            need(not any(a[k][k+1:]), "null pivot with coupling")
        else:
            for i in range(k+1, n):
                if a[i][k]:
                    z = F(a[i][k], pivot)
                    for j in range(k+1, n):
                        a[i][j] -= z*a[k][j]


def two(x, y, z):
    return [[F(x), F(y)], [F(y), F(z)]]


def kraw(n, alphabet, j, i):
    return sum((-1)**a*(alphabet-1)**(j-a)*math.comb(i, a)*math.comb(n-i, j-a)
               for a in range(j+1))


def mac(n, q):
    return [[kraw(n, q*q, j, i) for i in range(n+1)] for j in range(n+1)]


def shadow(n, j):
    return [(-1)**i*kraw(n, 4, j, i) for i in range(n+1)]


def swap_value(n, q, antisymmetric):
    # Fixed subset of antisymmetric sites. No orbit multiplicity.
    return sum(F(kraw(n, 2, w, antisymmetric), q**min(w, n-w)) for w in range(n+1))


def swap(n, K, d, q, dual):
    need(K == 1 and n == 2*(d-1), "AME parameters")
    fields(dual, ["weight"])
    w = dual["weight"]
    need(w > 0, "swap weight")
    # Local matrix of I - swap on unordered distinct pairs, zero on |aa>.
    blocks = []
    for a in range(q):
        for b in range(a):
            basis = [(a, b), (b, a)]
            blocks.append([[F(int(i == j)-int(i == j[::-1])) for j in basis] for i in basis])
    return -w*swap_value(n, q, n), blocks


def linear(n, K, d, q, dual):
    need(q == 2, "spin alphabet")
    fields(dual, ["reverse"+str(i) for i in range(d)] + ["spin"])
    m = mac(n, q)
    sp = shadow(n, d-2)
    # Sum of reversed KL equalities and the shadow. Cancel all nonconstant
    # coefficients with one diagonal Gram on the nonempty Pauli shells.
    row = [dual["spin"]*sp[i] -
           sum(dual["reverse"+str(j)]*(K*m[j][i]-q**n*int(i == j)) for j in range(d))
           for i in range(n+1)]
    gram = [[-row[i]*int(i == j) for j in range(1, n+1)] for i in range(1, n+1)]
    return -row[0], [gram]


def shell(n, K, d, q, dual):
    """Combine the fixed-rank equalities, split-site shadow and shell squares."""
    need(q == d == 2 and n >= 9 and n % 2 == 1, "detection parameters")
    N = n-1
    h = F(2**(n-2), K)
    need(1 <= h <= F(6, 5), "density")
    m = mac(n, q)
    lam = shadow(N, 1)
    parity = shadow(n, 0)
    # Interpolate the affine dual on weights 2,N,n.
    beta = F(lam[N]-lam[2]*(n-2), N-2)
    gamma = F(-beta-lam[N], 2)
    alpha = -beta*n-gamma
    need(dual["spin"] == gamma > 0, "spin multiplier")
    phi = [alpha+beta*i-gamma*parity[i]-(n-i)*(lam[i] if i < n else 0)
           for i in range(n+1)]
    need(phi[2] == phi[N] == phi[n] == 0 and min(phi[2:]) >= 0, "interpolation")
    need(all(m[0][i] == 1 and m[1][i] == 3*n-4*i for i in range(n+1)), "KL rows")
    b = 4*h*alpha+3*n*h*beta-phi[0]+n*lam[0]*((h-1)**2-1)
    need(b == 3*N*n*h*h-(3*N*N+15*N-4)*h+8*N, "constant term")
    C = dual["energy"]
    B = dual["edge"]
    need(B > 0 and C > 0, "shell weights")
    f = [v-lam[N] for v in lam]
    need(lam[N] == -N and lam[0] == 3*N, "center")
    # Even i uses (r*t,u), odd i uses (t,r*u). Both costs are taken
    # from odd shells. Only the residuals after subtraction are available.
    blocks = []
    spent = [F(0)]*(n+1)
    spent[1] = N*(3*h-2)+(B+C)*(2*h-1)-beta*h
    for i in range(1, N+1):
        price = dual["price"+str(i)]
        if i % 2 == 0:
            blocks.append(two(B, f[i], price))
            need(C >= f[i], "even energy")
            spent[i+1] += (i+1)*price
        else:
            blocks.append(two(price, f[i], C-f[i]))
            spent[i] += (n-i)*price
    psi = [v-z for v, z in zip(phi, spent)]
    for i in range(1, n+1):
        direct = psi[i]
        if i % 2:
            if i == 1:
                direct += N*(3*h-2)+(B+C)*(2*h-1)-beta*h
            else:
                direct += i*dual["price"+str(i-1)]
            if i < n:
                direct += (n-i)*dual["price"+str(i)]
        need(direct == phi[i], "unbalanced shell costs")
    need(min(psi[1:]) >= 0, "shell slack")
    return b, psi, h, gamma, blocks


def locality(n):
    """Squared constants for tr(H^3), the weight-four part and HS norm of H^2."""
    # z = sum of squared edge masses, S = sum of squared vertex masses.
    # S >= max(4/n, 2z). The two affine maxima occur at their crossing.
    z = F(2, n)
    S = 2*z
    triangle = 2*(4-3*S+2*z)
    determinant = F(3, 2)**2*z
    disjoint = 2**2*math.comb(4, 2)*F(1, 4)*(1-S+z)
    # Bound the norm of paths by sqrt(8) and cofactors by 2/sqrt(3).
    need(8 < F(17, 6)**2 and F(4, 3) < F(7, 6)**2, "local paths")
    need(1+4**2+disjoint <= 5**2, "fourth moment")
    return triangle+determinant, disjoint, 5


def moment(n, b, psi, h, g, dual, blocks):
    N = n-1
    c = N-2
    t = (N-1)*h-N
    need(b > 0 and t > 0, "moment range")
    # Sum of c_i W_i, i positive. At the two highest weights c_i vanishes.
    coeff = [n-i-int(i % 2 == 0)-h*int(i == 1) for i in range(n+1)]
    need(coeff[2] == c and coeff[N] == coeff[n] == 0, "weight equation")
    rho, sigma = dual["even"], dual["odd"]
    need(2*g >= 8 and psi[4] == 8*coeff[4] > 0, "pair budget")
    for i in range(1, n+1):
        if i != 2:
            rate = sigma if i % 2 else rho
            need(0 <= 8*coeff[i] <= psi[i] and coeff[i]**2 <= rate*psi[i],
                 "residual norm")
    A = F(t-F(b, 8), c)
    u = dual["root"]
    need(0 < u and u*u <= A, "lower square root")
    C2, D2, D = locality(n)
    v, w = dual["cubic"], dual["quartic"]
    need(v > 0 and w > 0, "tangent scales")
    # Upper tangent sqrt(z) <= (z+v^2)/(2v), separately for both radicals.
    intercept = 1-F(F(C2*t, c)+v*v, 2*v)-F(w, 2)
    slope = F(D2, 2*w*psi[4])-F(C2, 16*c*v)
    need(slope >= 0 and c*(intercept-slope*b) > t, "moment lower bound")
    p, r, l, L0 = (dual[k] for k in ("p", "r", "lambda", "tangent"))
    need(p >= r > 0 and l > 0, "Young weights")
    # Three Young squares, tangent of L^2 and two radical tangents.
    for scale in (p, r, l*g):
        blocks.append(two(scale, -1, F(1, scale)))
    for scale in (v, w):
        blocks.append(two(F(1, 2*scale), F(-1, 2), F(scale, 2)))
    blocks.append(two(p, -p*L0, p*L0**2))
    M = 2*c*u+2*p*L0-2*(p+r)*h-F(h, l*g)
    need(M > 0, "substitution direction")
    mu = dual["budget"]
    need(mu >= F(sigma, r) and mu >= F(rho, p)+M*slope and mu > l, "budget multiplier")
    cost = F(((p-r)*h*D)**2, (mu-l)*g)
    blocks.append(two((mu-l)*g, -(p-r)*h*D, cost))
    return M*intercept-2*t*u+p*(A-L0**2)-mu*b-cost


def prove(target, dual):
    method, n, K, d, q = target
    need(all(x >= 0 for x in dual.values()), "negative multiplier")
    if method == "swap":
        gap, blocks = swap(n, K, d, q, dual)
    elif method == "linear":
        gap, blocks = linear(n, K, d, q, dual)
    else:
        keys = ["spin", "energy", "edge"]+["price"+str(i) for i in range(1, n)]
        if method == "moment":
            keys += ["even", "odd", "root", "cubic", "quartic", "p", "r",
                     "lambda", "tangent", "budget"]
        fields(dual, keys)
        b, psi, h, g, blocks = shell(n, K, d, q, dual)
        if method == "shell":
            gap = -b
        else:
            gap = moment(n, b, psi, h, g, dual, blocks)
    need(gap > 0, "no strict contradiction")
    for matrix in blocks:
        psd(matrix)
    return gap, blocks


def header(target):
    method, n, K, d, q = target
    return {"n": n, "K": K, "d": d, "q": q,
            "scope": "pure-state" if method == "swap" else "general"}


def verify(name, raw):
    need(name in TARGETS and type(raw) is bytes and len(raw) <= 262144, "target or size")
    try:
        doc = json.loads(raw.decode("utf8"), object_pairs_hook=pairs, parse_float=bad_number,
                         parse_constant=bad_number)
    except Invalid:
        raise
    except (ValueError, RecursionError) as exc:
        # Malformed UTF-8 or JSON, oversized integer literals and deep nesting are
        # rejections of the certificate, reported through the checker's own exception.
        raise Invalid("malformed JSON: "+type(exc).__name__) from None
    fields(doc, ["schema", "theorem", "method", "dual", "blocks", "U", "gap"])
    target = TARGETS[name]
    need(doc["schema"] == "QEC-v1" and doc["method"] == target[0], "method")
    expected = header(target)
    fields(doc["theorem"], expected)
    for key, value in expected.items():
        got = doc["theorem"][key]
        need(type(got) is type(value) and got == value, "header "+key)
    need(rational(doc["U"]) == expected["K"]-1, "conclusion")
    need(type(doc["dual"]) is dict, "dual type")
    weights = {k: rational(x) for k, x in doc["dual"].items()}
    gap, grams = prove(target, weights)
    need(rational(doc["gap"]) == gap, "gap mismatch")
    for i, block in enumerate(array(doc["blocks"], len(grams))):
        fields(block, ["index", "gram"])
        need(integer(block["index"]) == i, "index")
        size = len(grams[i])
        gram = [[rational(x) for x in array(row, size)] for row in array(block["gram"], size)]
        psd(gram)
        need(gram == grams[i], "Gram reconstruction")
    return gap, len(grams)


def read(name):
    with open(ROOT+"/certificates/"+name+".json", "rb") as stream:
        return stream.read(262145)


def pauli(a, b):
    # I,X,Y,Z. Second coordinate is the exponent of the imaginary unit.
    if not a or not b or a == b:
        return a ^ b, 0
    return a ^ b, (1 if b == a % 3+1 else 3)


def local_products():
    """Exhaust ordered two-body Pauli products on the union of up to four sites."""
    words = [tuple((w >> (2*i)) & 3 for i in range(4)) for w in range(256)]
    support = {w: {i for i, a in enumerate(w) if a} for w in words}
    terms = [w for w in words if len(support[w]) == 2]
    paths, cofactors, matchings = {}, {}, {}
    for a in terms:
        for b in terms:
            parts = [pauli(x, y) for x, y in zip(a, b)]
            value = tuple(entry[0] for entry in parts)
            phase = sum(entry[1] for entry in parts) % 4
            reverse = sum(pauli(y, x)[1] for x, y in zip(a, b)) % 4
            need((phase+reverse) % 4 == 0, "adjoint")
            if phase % 2:
                continue
            overlap = len(support[a] & support[b])
            if a == b:
                need(phase == 0 and not any(value), "scalar product")
            elif overlap == 2:
                need(support[value] == support[a], "cofactor support")
                # Pauli products on two different axes give minus the product
                # of their orientation signs in the cofactor expansion.
                orientations = [1 if y == x % 3+1 else -1 for x, y in zip(a, b) if x]
                need((-1)**(phase//2) == -math.prod(orientations), "cofactor sign")
                cofactors[value] = cofactors.get(value, 0)+1
            elif overlap == 1:
                need(phase == 0 and support[value] == support[a] ^ support[b], "path")
                paths[value] = paths.get(value, 0)+1
            else:
                need(phase == 0 and len(support[value]) == 4, "disjoint support")
                matchings[value] = matchings.get(value, 0)+1
    need(all(cofactors[w] == 4 and paths[w] == 12 for w in terms), "local counts")
    need(len(matchings) == 3**4 and set(matchings.values()) == {6}, "pairings")


def algebra():
    local_products()
    for a in range(4):
        for b in range(4):
            for c in range(4):
                ab, k = pauli(a, b)
                bc, l = pauli(b, c)
                x, r = pauli(ab, c)
                y, s = pauli(a, bc)
                need(x == y and (k+r-l-s) % 4 == 0, "Pauli associativity")
    # Check spin reversal by transposition and Y conjugation.
    for a in range(4):
        i, k = pauli(2, a)
        j, l = pauli(i, 2)
        need(j == a and (k+l+2*int(a == 2)) % 4 == 2*int(a != 0), "spin")
    for n, q in sorted({(t[1], t[4]) for t in TARGETS.values()}):
        m = mac(n, q)
        for i in range(n+1):
            for j in range(n+1):
                need(sum(m[i][k]*m[k][j] for k in range(n+1)) ==
                     int(i == j)*q**(2*n), "MacWilliams involution")
    # Direct character sums over Pauli strings vs the shadow transform.
    for n in range(1, 5):
        for i in range(n+1):
            counts = [0]*(n+1)
            for error in range(4**n):
                signs, weight = i, 0
                for site in range(n):
                    letter = (error >> (2*site)) & 3
                    weight += int(letter != 0)
                    signs += pauli(letter, int(site < i))[1] % 2
                counts[weight] += (-1)**signs
            need(counts == [shadow(n, j)[i] for j in range(n+1)], "shadow character")
    for n in range(1, 6):
        for j in range(n+1):
            for q in (2, 3, 4):
                direct = sum(F((-1)**((s & ((1 << j)-1)).bit_count()),
                               q**min(s.bit_count(), n-s.bit_count())) for s in range(1 << n))
                need(direct == swap_value(n, q, j), "swap expansion")
    # Split-site Parseval identities as quadratic polynomial identities.
    for h in (F(1), F(11, 10), F(6, 5)):
        for r in (F(0), F(1, 3), F(1)):
            x, y = 1+r, 1-r
            need(F(h*(x*x+y*y), 2) == h*(1+r*r) and
                 F(h*(x*x-y*y), 2) == 2*h*r, "Parseval")
            need(x-r*x == y+r*y == 1-r*r, "site elimination")
    psd([[0, 0], [0, 1]])
    for bad in ([[0, 1], [1, 1]], [[1, 2], [2, 1]], [[1, 0], [1, 1]]):
        try:
            psd(bad)
        except Invalid:
            continue
        raise Invalid("PSD negative test")


def main():
    audit()
    algebra()
    print("purity floats=0 true_div=0 assert=0 imports=stdlib")
    print("PASS MacWilliams, spin, Pauli products, two-body contractions, swap, site identities, PSD tests")
    digest = hashlib.sha256()
    total = 0
    for name, target in TARGETS.items():
        raw = read(name)
        gap, count = verify(name, raw)
        digest.update(name.encode("ascii")+b"\0"+hashlib.sha256(raw).digest())
        total += count
        method, n, K, d, q = target
        print("PASS", name, method, header(target)["scope"], "n", n, "K", K, "d", d,
              "q", q, "U", K-1, "blocks", count, "gap", gap)
    print("VERIFIED", len(TARGETS), "blocks", total, "portfolio_sha256", digest.hexdigest())


if __name__ == "__main__":
    main()
