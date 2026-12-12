"""Verify integer and field certificates independently of the producer."""

from fractions import Fraction


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(x):
    return type(x) is int


def boundary(simplex):
    """Oriented boundary, written out in dimensions 0, 1 and 2."""
    if len(simplex) == 1:
        return {}
    if len(simplex) == 2:
        a, b = simplex
        return {(a,): -1, (b,): 1}
    a, b, c = simplex
    return {(a, b): 1, (a, c): -1, (b, c): 1}


def gaussian(rows, p):
    """Row echelon rank. Characteristic zero uses rational arithmetic."""
    basis = {}
    for row in rows:
        r = {i: x % p if p else Fraction(x) for i, x in enumerate(row) if x}
        while r:
            i = min(r)
            if not r[i]:
                del r[i]
            elif i not in basis:
                inv = pow(r[i], -1, p) if p else 1/r[i]
                basis[i] = {j: (x*inv) % p if p else x*inv for j, x in r.items()}
                break
            else:
                c = r[i]
                for j, x in basis[i].items():
                    v = r.get(j, 0) - c*x
                    if p:
                        v %= p
                    if v:
                        r[j] = v
                    else:
                        r.pop(j, None)
    return len(basis)


def check_smith(form, matrix, m, n):
    """Start at the claimed normal form and undo the basis changes."""
    factors = form["diagonal"]
    require(set(form) == {"diagonal", "operations"} and len(factors) <= min(m, n),
            "invalid Smith shape")
    require(all(integer(x) and x > 0 for x in factors) and
            all(y % x == 0 for x, y in zip(factors, factors[1:])), "invalid Smith factors")
    a = [[0]*n for _ in range(m)]
    for i, x in enumerate(factors):
        a[i][i] = x
    for op in reversed(form["operations"]):
        require(isinstance(op, list) and op and all(map(integer, op[1:])), "invalid operation")
        if op[0] == "neg":
            require(len(op) == 2 and 0 <= op[1] < m, "invalid sign change")
            a[op[1]] = [-x for x in a[op[1]]]
            continue
        require(len(op) == 4 and op[0] in ("r", "c"), "invalid operation tag")
        axis, i, j, q = op
        size = m if axis == "r" else n
        require(0 <= i < size and 0 <= j < size and i != j, "non-unimodular operation")
        for h in range(n if axis == "r" else m):
            r, s, t, u = (i, h, j, h) if axis == "r" else (h, i, h, j)
            if q:
                a[r][s] -= q * a[t][u]
            else:
                a[r][s], a[t][u] = a[t][u], a[r][s]
    require(a == matrix, "Smith certificate does not recover the boundary")
    return factors


def check_square(d1, d2):
    # Evaluate each column product in the four requested rings.
    for column in zip(*d2):
        nz = [(i, x) for i, x in enumerate(column) if x]
        for row in d1:
            products = [row[i]*x for i, x in nz]
            require(sum(products) == 0, "nonzero integer boundary square")
            for p in (2, 3):
                require(sum(x % p for x in products) % p == 0, "nonzero finite boundary square")
            require(sum(map(Fraction, products)) == 0, "nonzero rational boundary square")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def check_torsion(witness, d1, d2):
    z, w, dual = (witness[k] for k in ("z", "w", "dual"))
    require(set(witness) == {"z", "w", "dual"} and all(map(integer, z+w+dual))
            and len(z) == len(dual) == len(d2) and len(w) == len(d2[0]), "bad torsion vectors")
    require(any(c % 2 for c in w), "zero mod-two top cycle")
    require(all(dot(r, z) == 0 for r in d1), "torsion chain is not closed")
    require(all(dot(r, w) == 2*x for r, x in zip(d2, z)), "missing integral double boundary")
    require(all(c in (0, 1) for c in dual) and all(dot(dual, c) % 2 == 0 for c in zip(*d2)),
            "invalid mod-two cocycle")
    require(dot(z, dual) % 2 == 1, "cocycle does not detect torsion")


def check_chain(record, order):
    basis = [[s for _, s in order if len(s) == k] for k in (1, 2, 3)]
    v, e, f = map(len, basis)
    require(record["counts"] == [v, e, f] and record["chi"] == v-e+f, "wrong f-vector or chi")
    matrices = [record["d1"], record["d2"]]
    for matrix, rows, cols in zip(matrices, basis, basis[1:]):
        faces = [boundary(c) for c in cols]
        require(matrix == [[c.get(r, 0) for c in faces] for r in rows], "wrong incidence")
    check_square(*matrices)
    s1 = check_smith(record["smith1"], matrices[0], v, e)
    s2 = check_smith(record["smith2"], matrices[1], e, f)
    require(all(x == 1 for x in s1), "torsion in H0")
    require(set(record["betti"]) == {"Q", "2", "3"}, "missing field")
    for field, p in (("Q", 0), ("2", 2), ("3", 3)):
        r, s = (gaussian(matrix, p) for matrix in matrices)
        require([r, s] == [sum(not p or d % p != 0 for d in diag) for diag in (s1, s2)],
                "Gaussian and Smith ranks disagree")
        beta = record["betti"][field]
        require(beta == [v-r, e-r-s, f-s], "incorrect Betti vector")
        require(beta[0]-beta[1]+beta[2] == record["chi"], "Euler-Poincare mismatch")
    torsion = [d for d in s2 if d != 1]
    expected = record["case"] in ("rp2", "klein") and f > 0
    require(torsion == ([2] if expected else []) and ("torsion" in record) == expected,
            "wrong integral torsion")
    if expected:
        check_torsion(record["torsion"], *matrices)


def sparse(column, size, p):
    require(all(len(entry) == 2 and all(map(integer, entry)) and
                0 <= entry[0] < size and 0 < entry[1] < p for entry in column), "bad field entry")
    out = dict(column)
    require(len(out) == len(column) and list(out) == sorted(out), "repeated or unordered row")
    return out


def check_reduction(field, order, p):
    n = len(order)
    index = {s: i for i, (_, s) in enumerate(order)}
    require(len(field["R"]) == len(field["V"]) == n, "wrong reduction size")
    pivot, births = {}, set()
    for j, (_, simplex) in enumerate(order):
        r = sparse(field["R"][j], n, p)
        v = sparse(field["V"][j], n, p)
        require(v.get(j) == 1 and all(i <= j and len(order[i][1]) == len(simplex) for i in v),
                "V is not graded unit upper triangular")
        product = {}
        for i, x in v.items():
            for face, sign in boundary(order[i][1]).items():
                h = index[face]
                product[h] = product.get(h, 0) + x*sign
        require(r == {i: x % p for i, x in product.items() if x % p}, "R != DV")
        if not r:
            births.add(j)
        else:
            i = max(r)
            require(i in births and i not in pivot, "invalid or repeated low")
            pivot[i] = j
    pairs = [(i, pivot.get(i)) for i in sorted(births)]
    require(field["pairs"] == [list(pair) for pair in pairs], "wrong barcode pairs")
    bars = []
    for i, j in pairs:
        b, s = order[i]
        if j is None or order[j][0] != b:
            bars.append([len(s)-1, str(b), None if j is None else str(order[j][0])])
    require(bars == field["bars"], "wrong barcode endpoints")
    return pairs


def check_elder(order, pairs):
    # Label each connected component by its earliest vertex index.
    label, deaths = {}, {}
    for i, (_, s) in enumerate(order):
        if len(s) == 1:
            label[s[0]] = i
            deaths[i] = None
        if len(s) == 2:
            old, young = sorted(label[v] for v in s)
            if old != young:
                deaths[young] = i
                for v in label:
                    if label[v] == young:
                        label[v] = old
    require(deaths == {i: j for i, j in pairs if len(order[i][1]) == 1}, "elder rule mismatch")


def check_maps(states, order, pairs, p):
    """Check interval multiplicities via every induced rank H_k(s) -> H_k(t)."""
    for i, source in enumerate(states):
        a = sum(source["counts"])
        beta = source["betti"][str(p)]
        for target in states[i:]:
            b = sum(target["counts"])
            alive = [0, 0, 0]
            for birth, death in pairs:
                if birth < a and (death is None or death >= b):
                    alive[len(order[birth][1])-1] += 1
            if source is target:
                require(alive == beta and alive[0]-alive[1]+alive[2] == source["chi"],
                        "Euler curve or Betti mismatch")
            # B_k(t) intersect C_k(s) lies in Z_k(s). Its dimension is
            # rank(d_{k+1}(t)) minus the rank projected onto the new rows.
            ranks = [source["counts"][0]-beta[0], source["counts"][2]-beta[2]]
            image = beta[:]
            for k, key in enumerate(("d1", "d2")):
                matrix = target[key]
                new = matrix[source["counts"][k]:]
                image[k] += ranks[k] - gaussian(matrix, p) + gaussian(new, p)
            require(image == alive, "persistence rank mismatch")
