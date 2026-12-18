"""A second proof check using colour counts and inclusion-exclusion."""

from fractions import Fraction
from functools import cache
from math import comb, factorial


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def least_contacts(n, m, v):
    # For fixed gamma the minimum uses the one-sided bound at the
    # extremes. Remove i positions at each end and use pairs inside.
    w = n-1
    all_orders = comb(v, n) * n
    pair_factor = comb(v-n, w)
    middle = comb(v, 2*n-1)
    needed = 0
    for i in range((v+1)//2):
        left = all_orders - 2*m*n*comb(i, n)
        if left <= 0:
            break
        if middle == 0:
            return m*(m-1)+1
        needed = max(needed, (left*pair_factor + middle-1)//middle)
        middle -= 2*comb(i, w)*comb(v-1-i, w)
    if m*(comb(v//2, n)+comb((v+1)//2, n)) < comb(v, n):
        return m*(m-1)+1
    return min(needed, m*(m-1)+1)


@cache
def fact(i):
    return factorial(i)


@cache
def term(w, k):
    # Select k links, some required to lie entirely to the left,
    # the rest entirely to the right. Count orders of their kw points.
    num = sum(comb(k, i)*fact(w*i)*fact(w*(k-i)) for i in range(1, k))
    return Fraction((-1)**k * num, fact(w*k+1))


@cache
def disjoint(w, d):
    return sum(comb(d, k)*term(w, k) for k in range(2, d+1))


@cache
def component(w, shape):
    # Generate a connected component as actual subsets of bit positions.
    masks = [(1 << w)-1]
    width = w
    for anchor in {'one': (), 'two': (0,), 'fork': (0, 0), 'chain': (0, w)}[shape]:
        masks.append((1 << anchor) | (((1 << (w-1))-1) << width))
        width += w-1
    states = {}
    for left in range(1 << width):
        a = any(left & e == e for e in masks)
        b = any(left & e == 0 for e in masks)
        state = (left.bit_count(), a, b)
        states[state] = states.get(state, 0) + 1
    return states


@cache
def counts(w, shapes):
    if not shapes:
        return {(0, False, False): 1}
    result = {}
    for (l, a, b), x in counts(w, shapes[:-1]).items():
        for (r, c, d), y in component(w, shapes[-1]).items():
            state = (l+r, a or c, b or d)
            result[state] = result.get(state, 0) + x*y
    return result


@cache
def probability(w, shapes):
    states = counts(w, shapes)
    total = sum(states.values())
    size = total.bit_length()-1
    require(total == 1 << size, "incomplete component count")
    return sum(Fraction(value, (size+1)*comb(size, k))
               for (k, a, b), value in states.items() if a and b)


def cases(w, v, d, mode):
    if mode == "singles":
        yield disjoint(w, d)
    elif mode == "pairs":
        # A maximal matching leaves an independent set.
        unmatched = max(i for i in range(d+1) if (d-i)%2 == 0 and w*i < v)
        yield probability(w, ('two',)*((d-unmatched)//2) + ('one',)*unmatched)
    else:
        require(mode == "triples", "unknown mode")
        for forks in range(d//3+1):
            for chains in range((d-3*forks)//3+1):
                rest = d-3*(forks+chains)
                for pairs in range(rest//2+1):
                    if (rest-pairs)*w < v:
                        shapes = (('fork',)*forks + ('chain',)*chains
                                  + ('two',)*pairs + ('one',)*(rest-2*pairs))
                        yield probability(w, shapes)
                        break


def crosscheck(cert):
    limits = {5: 33, 6: 67, 7: 135, 8: 276, 9: 565}
    require(set(cert) == set(map(str, limits)), "uniformities")
    profile = (5,)*13 + (11,) + (12,)*7
    mass = sum(next(cases(4, 21, d, 'pairs')) for d in profile)
    require(mass == Fraction(27395150703507599, 27382523717448900), "pair obstruction")
    checked = 1
    for n, limit in limits.items():
        data = cert[str(n)]
        m = limit-1
        require(data['m'] == m, "edge count")
        w = n-1
        vertices = [v for v in range(2*n-1, m*n+1) if comb(v, 2) <= m*comb(n, 2)]
        require(vertices == [r["v"] for r in data["rows"]], "vertex coverage")
        for row in data["rows"]:
            v, mode = row["v"], row["mode"]
            base = next(d for d in range(1, v) if d*w >= v-1)
            slack = n*m-base*v
            checked += 1
            if mode == "degree":
                require(slack < 0, "degree exclusion")
                continue
            g = least_contacts(n, m, v)
            require(row["gamma"] == g, f"rank bound at {n}, {v}")
            if mode == "order":
                require(g > m*(m-1), "order exclusion")
                continue
            cap = g + w*(m*(m-1)-g) - (2*base*n*m-base*(base+1)*v)
            if mode == "moment":
                require(cap < 0, "moment exclusion")
                continue
            a, b, c = (Fraction(row[key]) for key in ("a", "b", "c"))
            total = c*v + slack*a + cap*b
            require(b >= 0 and total == Fraction(row["bound"]) < 1, "dual cost")
            for d in range(base, m+1):
                j = d-base
                if j > slack or 2*comb(j, 2) > cap:
                    continue
                price = c + j*a + 2*comb(j, 2)*b
                if price >= 1:
                    continue
                ps = list(cases(w, v, d, mode))
                require(ps and max(ps) <= price, f"dual constraint {n}, {v}, {d}")
                checked += len(ps)
    return checked


if __name__ == "__main__":
    import json
    from pathlib import Path
    print(crosscheck(json.loads(Path(__file__).with_name("certificate.json").read_bytes())["contacts"]))
