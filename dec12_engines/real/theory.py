"""Corollary 1.4 fallback. Fair signed tableaux on both polarities.

This is an unbounded decision algorithm in the computability sense. Use
solve.py for fast box certificates. A finite step budget can return None.
"""

import json
from itertools import count
from math import isqrt, lcm
import sys


def quantify(op, variables, f):
    for x in reversed(variables):
        f = (op, x, f)
    return f


def implies(p, q):
    return ("or", ("not", p), q)


def check(f, names=frozenset(), term=False):
    """Validate the public tuple language and reject unbound variables."""
    if term and ((type(f) is int and f in (0, 1)) or (isinstance(f, str) and f in names)):
        return
    if not isinstance(f, tuple) or not f or not isinstance(f[0], str):
        raise ValueError(f"invalid expression {f!r}")
    op = f[0]
    if not term and op in ("some", "all") and len(f) == 3 and isinstance(f[1], str):
        check(f[2], names | {f[1]})
        return
    arity = {"+": 2, "*": 2, "exp": 1} if term else {"=": 2, "<": 2, "not": 1, "and": 2, "or": 2}
    if op not in arity or len(f) != 1 + arity[op]:
        raise ValueError(f"invalid expression {f!r}")
    for t in f[1:]:
        check(t, names, term or op in ("=", "<"))


def field():
    """Ordered field, exp(0)=1 and a first-order epsilon-delta derivative."""
    x, y, z = "xyz"
    yield ("=", ("exp", 0), 1)
    yield ("<", 0, 1)
    for op, e in (("+", 0), ("*", 1)):
        yield ("all", x, ("=", (op, x, e), x))
        yield quantify("all", "xy", ("=", (op, x, y), (op, y, x)))
        yield quantify("all", "xyz", ("=", (op, (op, x, y), z), (op, x, (op, y, z))))
    yield ("all", x, ("some", y, ("=", ("+", x, y), 0)))
    yield ("all", x, ("or", ("=", x, 0), ("some", y, ("=", ("*", x, y), 1))))
    yield quantify("all", "xyz", ("=", ("*", x, ("+", y, z)), ("+", ("*", x, y), ("*", x, z))))
    yield quantify("all", "xy", ("or", ("=", x, y), ("or", ("<", x, y), ("<", y, x))))
    yield quantify("all", "xyz", implies(("and", ("<", x, y), ("<", y, z)), ("<", x, z)))
    yield quantify("all", "xyz", implies(("<", x, y), ("<", ("+", x, z), ("+", y, z))))
    yield quantify("all", "xy", implies(("and", ("<", 0, x), ("<", 0, y)), ("<", 0, ("*", x, y))))

    h, d, e = "hde"
    actual = ("exp", ("+", x, h))
    tangent = ("+", ("exp", x), ("*", h, ("exp", x)))
    error = ("*", h, e)
    positive = ("and", ("<", actual, ("+", tangent, error)), ("<", tangent, ("+", actual, error)))
    negative = ("and", ("<", ("+", actual, error), tangent), ("<", ("+", tangent, error), actual))
    near = ("and", ("<", h, d), ("<", 0, ("+", h, d)))
    control = ("and", implies(("<", 0, h), positive), implies(("<", h, 0), negative))
    delta = ("some", d, ("and", ("<", 0, d), ("all", h, implies(near, control))))
    yield quantify("all", (x, e), implies(("<", 0, e), delta))
    # Give every function value a name so that instantiating universals
    # only at named elements suffices even for nested terms.
    for op in ("+", "*"):
        yield quantify("all", "xy", ("some", z, ("=", (op, x, y), z)))
    yield ("all", x, ("some", y, ("=", ("exp", x), y)))


def unpair(n):
    diagonal = (isqrt(8 * n + 1) - 1) // 2
    j = n - diagonal * (diagonal + 1) // 2
    return diagonal - j, j


def schema(index):
    """Surjective coding of definable sets, v0 distinguished, v1,... parameters."""
    parameters = set()

    def term(n):
        i, tag = divmod(n, 6)
        a, b = unpair(i)
        if tag < 2:
            return tag
        if tag == 2:
            parameters.add(f"v{i}")
            return f"v{i}"
        if tag == 3:
            return ("exp", term(i))
        return ("+" if tag == 4 else "*", term(a), term(b))

    def formula(n):
        i, tag = divmod(n, 5)
        a, b = unpair(i)
        if tag < 2:
            return ("=" if tag == 0 else "<", term(a), term(b))
        if tag == 2:
            return ("not", formula(i))
        if tag == 3:
            return ("and", formula(a), formula(b))
        return ("some", f"v{a}", formula(b))

    p = formula(index)
    x = "v0"

    def upper(u):
        return ("all", x, implies(p, ("not", ("<", u, x))))

    bounded = ("and", ("some", x, p), ("some", "b", upper("b")))
    least = ("all", "l", implies(upper("l"), ("not", ("<", "l", "s"))))
    conclusion = ("some", "s", ("and", upper("s"), least))
    return quantify("all", sorted(parameters - {x}), implies(bounded, conclusion))


def clash(literals):
    """Congruence closure for ground terms. Strict order is irreflexive."""
    parent = {0: 0, 1: 1}

    def collect(t):
        if t not in parent:
            parent[t] = t
            if isinstance(t, tuple):
                for arg in t[1:]:
                    collect(arg)

    def find(t):
        while parent[t] != t:
            t = parent[t]
        return t

    for sign, op, a, b in literals:
        collect(a)
        collect(b)
        if sign and op == "=":
            parent[find(a)] = find(b)
    while True:
        classes = {}
        changed = False
        for t in parent:
            if isinstance(t, tuple):
                op, args = t[0], tuple(map(find, t[1:]))
                u = classes.setdefault((op, args), t)
                if find(t) != find(u):
                    parent[find(t)] = find(u)
                    changed = True
                # Apply identities in the equivalence classes, retaining
                # the original terms for congruences discovered later.
                if op == "exp":
                    if args[0] != find(0):
                        continue
                    u = 1
                elif op == "*" and find(0) in args:
                    u = 0
                else:
                    identity = find(0 if op == "+" else 1)
                    if identity not in args:
                        continue
                    u = args[1] if args[0] == identity else args[0]
                if find(t) != find(u):
                    parent[find(t)] = find(u)
                    changed = True
        if not changed:
            break
    order = set()
    for sign, op, a, b in literals:
        x, y = find(a), find(b)
        if x == y and sign != (op == "="):
            return True
        if op == "<":
            if (not sign, x, y) in order or (sign and (True, y, x) in order):
                return True
            order.add((sign, x, y))
    return False


def ground(term, env):
    if isinstance(term, str):
        return env[term]
    if isinstance(term, int):
        return term
    return (term[0], *(ground(t, env) for t in term[1:]))


def refuted(goal, polarity, limit):
    """Close every branch of the bounded tableau or stop at one open leaf."""
    initial = [(True, f, {}) for f in reversed(list(field()))] + [(polarity, goal, {})]
    # A FIFO of deferred instantiations includes a recurring schema task.
    # Fresh integers >= 2 name witnesses, with no distinctness assumption.
    pending = [(initial, [], [], [], 2, 0)]
    while pending:
        work, facts, universals, queue, fresh, steps = pending.pop()
        while True:
            if not work:
                if steps >= limit:
                    return False
                if steps == 0:
                    queue.append(0)
                steps += 1
                task = queue.pop(0)
                if isinstance(task, int):
                    work.append((True, schema(task), {}))
                    queue.append(task + 1)
                else:
                    work.append(task)
            sign, f, env = work.pop()
            op = f[0]
            if op == "not":
                work.append((not sign, f[1], env))
            elif op in ("all", "some"):
                _, x, body = f
                if sign == (op == "all"):
                    # Try a ground term mentioned opposite the bound variable
                    # immediately, e.g. the witness t in "some y, t = y".
                    if body[0] in ("=", "<") and x in body[1:]:
                        other = body[2] if body[1] == x else body[1]
                        outer = {k: v for k, v in env.items() if k != x}
                        try:
                            candidate = ground(other, outer)
                        except KeyError:
                            pass  # the term itself depends on x
                        else:
                            work.append((sign, body, {**env, x: candidate}))
                    universals.append((sign, x, body, env))
                    queue.extend((sign, body, {**env, x: t}) for t in range(fresh))
                else:
                    work.append((sign, body, {**env, x: fresh}))
                    queue.extend((s, b, {**e, v: fresh}) for s, v, b, e in universals)
                    fresh += 1
            elif op in ("and", "or"):
                right = (sign, f[2], env)
                if sign == (op == "and"):
                    work.append(right)
                else:
                    pending.append((work + [right], facts.copy(), universals.copy(),
                                    queue.copy(), fresh, steps))
                work.append((sign, f[1], env))
            else:
                facts.append((sign, op, ground(f[1], env), ground(f[2], env)))
                if clash(facts):
                    break
    return True


def decide(f, limit=None):
    """A finite resource limit is optional. None as a result means unresolved."""
    check(f)
    for stage in count():
        budget = 0 if stage == 0 else 1 << (stage - 1)
        if limit is not None:
            budget = min(limit, budget)
        for value in (True, False):
            if refuted(f, not value, budget):
                return value
        if limit is not None and budget >= limit:
            return None


def sentence(box, polys):
    """Translate an existential box query, clearing denominators with positive LCMs."""
    names = tuple(f"x{i}" for i in range(len(box)))

    def natural(k):
        if k <= 1:
            return k
        double = ("*", ("+", 1, 1), natural(k // 2))
        return ("+", double, 1) if k % 2 else double

    def product(factors):
        if len(factors) == 1:
            return factors[0]
        i = len(factors) // 2
        return ("*", product(factors[:i]), product(factors[i:]))

    def constraint(terms, kind):
        d = lcm(*(c.denominator for c, _ in terms))
        sides = [0, 0]
        for c, factors in terms:
            if c:
                t = product([natural(abs(int(d * c))), *factors])
                sides[c < 0] = ("+", sides[c < 0], t)
        a, b = sides
        return {"eq": ("=", a, b), "gt": ("<", b, a), "ge": ("not", ("<", a, b))}[kind]

    conditions = []
    for x, interval in zip(names, box):
        conditions.append(constraint([(1, [x]), (-interval.lo, [])], "ge"))
        conditions.append(constraint([(-1, [x]), (interval.hi, [])], "ge"))
    for group, kind in zip(polys, ("eq", "gt", "ge"), strict=True):
        for f in group:
            terms = []
            for (p, k), c in f.items():
                factors = []
                for x, a, b in zip(names, p, k):
                    factors.extend([x] * a + [("exp", x)] * b)
                terms.append((c, factors))
            conditions.append(constraint(terms, kind))
    result = conditions.pop()
    for p in conditions:
        result = ("and", p, result)
    return quantify("some", names, result)


if __name__ == "__main__":
    def freeze(x):
        return tuple(map(freeze, x)) if isinstance(x, list) else x

    print(json.dumps(decide(freeze(json.loads(sys.argv[1])))))
