#!/usr/bin/env python3
"""Independent exact audit. No execution or import of the candidate verifier.
The LP solver works from the inequalities alone. A separate reader audits
the supplied literal witnesses. No external packages or randomized tests.
"""
from fractions import Fraction as Rat
from pathlib import Path
from math import comb, prod
from itertools import product
from collections import Counter
import ast
import re

half = Rat(1, 2)
checks = 0
kills = Counter()


class Fault(Exception):
    pass


def test(value, label):
    global checks
    checks += 1
    if not value:
        raise Fault(label)


def attack(group, code, proc, *args):
    try:
        proc(*args)
    except Fault as exc:
        test(exc.args == (code,), (group, code, exc.args))
        kills[group] += 1
    else:
        raise Fault(("mutation escaped", group, code))


# Affine forms, with 0 denoting the homogeneous constant coordinate.
class Form(dict):
    def __init__(self, value=0):
        if isinstance(value, dict):
            super().__init__((k, Rat(w)) for k, w in value.items() if w)
        else:
            super().__init__({0: Rat(value)} if value else {})

    def __add__(self, other):
        v = self.copy()
        for k, c in Form(other).items():
            v[k] = v.get(k, 0) + c
        return Form(v)

    __radd__ = __add__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, c):
        return Form({k: v*c for k, v in self.items()})

    __rmul__ = __mul__

    def at(self, solution):
        return sum(c * (solution[k] if k else 1) for k, c in self.items())


def var(k):
    return Form({k: 1})


def identity(rows, prices, goal):
    test(all(p >= 0 for p in prices.values()), 'price sign')
    test(sum((rows[k]*w for k, w in prices.items()), Form()) == goal, 'affine identity')


def maximize(rows, objective):
    """Exact dictionary simplex. Bland pivots, common artificial variable.
    Return a primal point and a separately checked dual including lower bounds.
    """
    vs = sorted(set().union(objective, *rows.values()) - {0})
    ids = {k: j+1 for j, k in enumerate(vs)}
    slack = {k: j for j, k in enumerate(rows, len(ids)+1)}
    art = len(vs)+len(rows)+1
    def code(row):
        return {ids[k] if k else 0: v for k, v in row.items()}
    tab = {slack[k]: code(row) for k, row in rows.items()}
    basis0 = code(objective)
    tab[-1] = basis0
    def pivot(i, j):
        old = tab.pop(i)
        w = old.pop(j)
        new = {k: -a/w for k, a in old.items()}
        new[i] = Rat(1)/w
        for row in tab.values():
            fac = row.pop(j, None)
            if fac:
                for k, a in new.items():
                    b = row.get(k, 0) + fac*a
                    if b:
                        row[k] = b
                    else:
                        row.pop(k, None)
        tab[j] = new
    def run(index):
        for count in range(20000):
            entering = [j for j, c in tab[index].items() if j and c > 0]
            if not entering:
                return
            j = min(entering)
            candidates = [(-r.get(0, Rat(0))/r[j], i)
                          for i, r in tab.items() if i > 0 and r.get(j, 0) < 0]
            test(candidates, 'unbounded')
            step, i = min(candidates)
            test(step >= 0, 'primal feasibility')
            pivot(i, j)
        raise Fault('pivot limit')
    b, i = min((r.get(0, 0), i) for i, r in tab.items() if i > 0)
    if b < 0:
        for j in tab:
            if j > 0:
                tab[j][art] = Rat(1)
        tab[-2] = {art: Rat(-1)}
        pivot(i, art)
        run(-2)
        test(tab.pop(-2).get(0, 0) == 0, 'empty polytope')
        if art in tab:
            if tab[art]:
                pivot(art, min(tab[art]))
            else:
                del tab[art]
        for row in tab.values():
            row.pop(art, None)
    run(-1)
    obj = tab[-1]
    value = obj.get(0, Rat(0))
    sol = {k: tab.get(j, {}).get(0, Rat(0)) for k, j in ids.items()}
    cert = {k: -obj[j] for k, j in slack.items() if j in obj}
    bounds = {('nonneg', k): -obj[j] for k, j in ids.items() if j in obj}
    full = {**rows, **{key: var(key[1]) for key in bounds}}
    identity(full, {**cert, **bounds}, value-objective)
    test(all(v >= 0 for v in sol.values()) and all(r.at(sol) >= 0 for r in rows.values()), 'LP primal')
    test(objective.at(sol) == value, 'LP objective')
    return value, sol, cert, bounds


def wall(n, p, length):
    result = {}
    x = Form(1)
    for i in range(1, length+1):
        y, a, v = (var(letter+str(i)) for letter in 'xav')
        f = var('g') + p*(x-1)
        result['C'+str(i)] = v-a-n*f
        result['F'+str(i)] = a-f
        result['L'+str(i)] = (n-1)*y-v
        if i > 1:
            result['S'+str(i)] = vol-x-v
            result['H'+str(i)] = short+(n-2)*y-v
        x, vol, short = y, v, a
    return result


def constraints(n, p, g, data, straight):
    # Also evaluated numerically on independent data. No normalization by x.
    X = Rat(1)
    for i, (y, a, b) in enumerate(data, 1):
        f, h = g+p*(X-1), g+p*(y-1)
        volume = a+(n-1)*b
        yield 'axes', i, b-a
        yield 'duration', i, y-b
        yield 'fit', i, a-f
        yield 'out', i, volume-a-n*f
        yield 'last', i, (n-1)*y-volume
        yield 'wait', i, volume-y-n*h
        yield 'round', i, X+h-2*b
        if i == 1:
            yield 'root', i, 1-y
        else:
            yield 'inside', i, last_long-y
            yield 'shrink', i, last_short-a
            yield 'side', i, last_short+(n-2)*y-volume
            yield 'turn', i, last_short+(n-2)*b-n*f
            yield 'stage', i, last_volume-X-volume
            if straight:
                yield 'line', i, last_short-y
        X, last_short, last_long, last_volume = y, a, b, volume


def solve_chain(n, p, count, straight, fixed=None):
    g = var('g') if fixed is None else Form(fixed)
    margin = Form() if fixed is None else var('m')
    pts = [tuple(var(s+str(i)) for s in 'xab') for i in range(1, count+1)]
    rows = {(k, i): val-margin for k, i, val in constraints(n, p, g, pts, straight)}
    end = g+p*(pts[-1][0]-1)
    rows['end+'], rows['end-'] = end, -end
    value, sol, cert, bounds = maximize(rows, g if fixed is None else margin)
    return value, [tuple(v.at(sol) for v in row) for row in pts], cert, bounds


def alpha(g):
    return Rat(1)/(1-g)


def audit_walls():
    # Elimination after multiplying by B. Grid values supplement the
    # all-parameter algebra in the report.
    for n, p in product(range(2, 33), (half, Rat(3, 5), Rat(2, 3), Rat(15, 16))):
        B = n-1
        t = (n+1)*p
        beta = 1/p-1
        goal = B*p/(1+t)
        test(alpha(goal) == (n+2+beta)/(3+beta), 'conversion')
        if t < B-1:
            test(p < goal, 'cap')
            continue
        prices = dict(C1=t+1-B, F1=t+1-B, L1=t+1, S2=B, C2=B, F2=B)
        target = (n+1)*(B*p-(1+t)*var('g'))
        rows = wall(n, p, 2)
        identity(rows, prices, target)
        if n == 4 and p == half:
            for k in prices:
                attack('universal', 'affine identity', identity, rows, {**prices, k: 0}, target)
    print('Two-level elimination and cap split OK. beta=1 universal:',
          *(alpha(Rat(n-1, n+3)) for n in range(2, 6)))
    rows = wall(5, half, 6)
    opt, _, dual, extra = maximize(rows, var('g'))
    test(opt == Rat(9659, 19508) and not extra, 'six-level optimum')
    published = [
        (38, 0, 919, 0, 0), (1118, 0, 199, 881, 38), (364, 0, 0, 0, 1118),
        (1040, 0, 0, 754, 364), (338, 338, 0, 78, 1040), (780, 780, 0, 780, 0)]
    prices = {s+str(i): v for i, line in enumerate(published, 1)
              for s, v in zip('CFLSH', line) if v}
    target = 9659-19508*var('g')
    identity(rows, prices, target)
    test({k: 19508*w for k, w in dual.items()} == prices, 'independent prices')
    for k, w in prices.items():
        attack('omitted row', 'affine identity', identity, rows, {**prices, k: 0}, target)
        attack('reversed row', 'affine identity', identity, {**rows, k: -rows[k]}, prices, target)
    attack('sign', 'price sign', identity, rows, {**prices, 'F5': -338}, target)
    trial = {'g': half}
    for i in range(1, 7):
        t = Rat(3, 4)**i
        trial.update({'x'+str(i): t, 'v'+str(i): 4*t, 'a'+str(i): 2*t/3})
    for name, form in rows.items():
        predicted = -trial['x'+str(int(name[1])-1)]/12 if name[0] == 'H' else 0
        test(form.at(trial) == predicted, 'critical ray')
    gap = -sum(w*rows[name].at(trial) for name, w in prices.items())
    test(gap == 95 and 2-alpha(opt) == 2*gap/9849 and alpha(opt)-Rat(99, 50) == Rat(349, 492450), 'deficit')
    print('d6: 18 prices independently recovered, weighted deficit', gap, 'shortfall', 2-alpha(opt))
    relaxed = {k: v for k, v in wall(5, half, 8).items() if k[0] != 'F'}
    value, _, _, lower = maximize(relaxed, var('g'))
    test(set(lower) == {('nonneg', 'a7'), ('nonneg', 'a8')}, 'no-fit signs')
    test(alpha(value) == Rat(1440313, 721920) < Rat(19952, 10000), 'no-fit rate')
    print('No fit with nonnegative physical short exponents: alpha <=', alpha(value))
    return prices


def grade(n, p, g, data, straight, strict, d3=False):
    test(0 < g < p and half <= p < 1, 'range')
    test(data[-1][0] == 1-g/p, 'terminal')
    margins = []
    for reason, i, slack in constraints(n, p, g, data, straight):
        if d3 and reason in ('last', 'wait'):
            test(slack == 0, 'constant cost')
        else:
            test(slack > 0 if strict else slack >= 0, reason)
            margins.append(slack)
    return min(margins)


def validate_levels(n, start, end, width, after, path, line, final):
    X, a, b = start
    D, c, h = end
    v = c+(n-1)*h
    test(path[0] == start and path, 'entrance')
    for k, (t, r, s) in enumerate(path):
        test(r <= s, 'axis alignment')
        test(r+(n-1)*s > t+max(v, n*width), 'future')
        at_end = k+1 == len(path)
        y, u, z = (end if not final else (D, D*Rat(13, 20), D*Rat(13, 20))) if at_end else path[k+1]
        test(t > y > s and r > u and s > z, 'separation')
        if not at_end or final:
            test(y+n*width < u+(n-1)*z, 'internal wait')
            test(y+n*width < s+u+(n-2)*z, 'internal departure')
        else:
            test(y+n*after < v and width < c <= h < D and 2*h < X+after, 'width change')
            if line:
                test(r == s and r+(n-1)*h > y+n*width, 'straight path')
            else:
                test(s+(n-1)*h > y+n*width, 'first leg')
                test(r+s+(n-2)*h > y+n*width, 'second leg')


def interpolate(n, p, g, data, straight):
    # Use rational convex interpolation, without a decimal grid. Stop as
    # soon as a direct cut to the last displacement is feasible.
    B = n-1
    x, a, b = data[0]
    rho = (2 + max(x, (1+a+B*b)/n))/3
    cur = (Rat(1), rho, rho)
    counts = []
    for j, nxt in enumerate(data+[(data[-1][1]/2, Rat(0), Rat(0))]):
        X, a, b = cur
        D, c, h = nxt
        final = j == len(data)
        line = j == 0 or straight and not final
        f = g+p*(X-1)
        V = c+B*h
        lo = min(a, D)
        keys = [X-b, lo-c, D-h, (lo+B*D-D-max(V, n*f))/(n+1), D/5]
        if not final:
            keys += [B*h-n*f, (lo+(B-1)*h-n*f)/2]
        e = min(keys)/3
        test(e > 0 and b > D, 'interpolation room')
        factor = (b-D+e)/(X-D)
        test(0 < factor < 1, 'ratio')
        points = [cur]
        lam = factor
        while True:
            t = D+(X-D)*lam
            if t < lo-e+B*(D-e)-max(V, n*f):
                points.append((t, lo-e, D-e))
                break
            points.append((t, lo-e+(a-lo+e)*lam, D-e+(b-D+e)*lam))
            lam *= factor
            test(len(points) < 2000, 'termination')
        validate_levels(n, cur, nxt, f, g+p*(D-1), points, line, final)
        counts.append(len(points))
        cur = nxt
    return counts


def one_block():
    for p in (half, Rat(3, 5), Rat(2, 3), Rat(7, 8), Rat(999, 1000)):
        limit = p/(1+3*p)
        g = Rat(249, 1249) if p == half else Rat(99999, 100000)*limit
        for u, strict in ((limit, False), (g, True)):
            x = 1-u/p
            a = (x-u)/2
            b = x-a
            grade(2, p, u, [(x, a, b)], False, strict, True)
            test(2*b < 1 and a+b == x and 2*u <= b, 'ellipse')
            z = a/8
            tau = x-a/2
            test(b < tau < x-2*z and b-z < tau, 'inner step')
            test(alpha(limit) == (3*p+1)/(2*p+1), 'd3 rate')
    test(1-2*Rat(5, 8) == -Rat(1, 4) and Rat(5, 8) < Rat(3, 4) < 1, 'upper series')
    test(Rat(13, 20) < Rat(4, 5) < 1 and 1-2*Rat(13, 20) == -Rat(3, 10), 'tail series')
    print('d3 ellipse: inclusive 1249/1000, closed 5/4; two constant prices plus inner entry checked')


def frontier():
    # n, p, number of platforms, straight restriction, strict rate, closed rate
    cases = [(3, half, 2, False, Rat(100, 67), Rat(3, 2)),
             (4, half, 4, False, Rat(1000, 573), Rat(7, 4)),
             (4, half, 4, True, Rat(500, 287), Rat(82, 47)),
             (5, half, 13, False, Rat(99, 50), Rat(19508, 9849)),
             (5, half, 12, True, Rat(983, 500), Rat(51762, 26321))]
    for p, sizes in [(Rat(2, 3), (2, 3, 5)), (Rat(3, 5), (2, 4, 6))]:
        for n, count in enumerate(sizes, 3):
            goal = (n-1)*p/(1+(n+1)*p)
            cases.append((n, p, count, False, alpha(Rat(99, 100)*goal), alpha(goal)))
    for n, p, count, line, inc, top in cases:
        best, opt, cert, lower = solve_chain(n, p, count, line)
        test(alpha(best) == top, 'closed optimum')
        grade(n, p, best, opt, line, False)
        g = 1-1/inc
        amount, points, _, _ = solve_chain(n, p, count, line, g)
        test(grade(n, p, g, points, line, True) == amount > 0, 'positive common margin')
        depth = interpolate(n, p, g, points, line)
        near = [tuple((999*u+v)/1000 for u, v in zip(y, z)) for y, z in zip(opt, points)]
        grade(n, p, (999*best+g)/1000, near, line, True)
        print('d%d beta=%s %s closed=%s inclusive=%s slack=%s levels=%d' %
              (n+1, 1/p-1, 'straight' if line else 'general', top, inc, amount, sum(depth)))
        if line:
            test(not lower, 'straight signs')
            print('  straight prices x%d:' % top.numerator,
                  ' '.join(k+str(i)+'='+str(w*top.numerator) for (k, i), w in cert.items()))
        if n == 5 and not line and p == half:
            print('  independent 99/50 triples (x,a,l):')
            for row in points:
                print('   ', *row)
            attack('schedule', 'line', grade, n, p, g, points, True, True)
            attack('schedule', 'terminal', grade, n, p, g+Rat(1, 10000), points, False, True)
            for name, bad in [('axes', points[0][2]), ('fit', g)]:
                y, a, b = points[0]
                attack('schedule', name, grade, n, p, g, [(y, bad, b)]+points[1:], False, True)


def read_data(source):
    # Treat only literal witness tables as data, never evaluate source code.
    def literal(e):
        if isinstance(e, (ast.List, ast.Tuple)):
            return [literal(a) for a in e.elts]
        if isinstance(e, ast.Dict):
            return {literal(k): literal(a) for k, a in zip(e.keys, e.values)}
        if isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and e.func.id == 'Q':
            return Rat(*(literal(arg) for arg in e.args))
        test(isinstance(e, ast.Constant) and type(e.value) in (int, bool, str), 'literal')
        return e.value
    return {stmt.targets[0].id: literal(stmt.value) for stmt in ast.parse(source).body
            if isinstance(stmt, ast.Assign) and isinstance(stmt.targets[0], ast.Name)
            and stmt.targets[0].id in ('WIT', 'OPT', 'HOLDER', 'FLOOR')}


def parse_linear(expr):
    # Homogeneous Lean expressions, evaluated at the formal scale H=1.
    def read(node):
        if isinstance(node, ast.Name):
            return Form(1) if node.id == 'H' else var(node.id)
        if isinstance(node, ast.Constant):
            return Form(node.value)
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        a, b = read(node.left), read(node.right)
        if isinstance(node.op, ast.Sub):
            return a-b
        if isinstance(node.op, ast.Add):
            return a+b
        test(isinstance(node.op, ast.Mult) and set(a) <= {0}, 'linear multiplier')
        return b*a.get(0, 0)
    a, b = expr.split('≤')
    return read(ast.parse(b.strip(), mode='eval').body)-read(ast.parse(a.strip(), mode='eval').body)


def check_lean(prices):
    lean = (Path(__file__).parent/'GdCounterAuditPlus.lean').read_text()
    code = re.sub(r'/-.*?-/', '', lean, flags=re.S)
    test(re.findall(r'^import (.+)', code, re.M) == ['Init'], 'imports')
    test(not re.search(r'\b(?:admit|sorry|axiom|unsafe|native_decide|extern)\b', code), 'proof shortcuts')
    decl = dict(re.findall(r'^theorem (\w+) (.*?)(?=\n\n)', code, re.M | re.S))
    test(len(decl) == 26, 'declaration count')
    prev = Form()
    for name in ['d6part'+str(i) for i in range(6, 0, -1)] + ['wallD'+str(d) for d in range(3, 7)]:
        body = decl.pop(name).split(':= by')[0]
        n = 5 if 'part' in name else int(name[-1])-1
        rows = wall(n, half, 6)
        got = set()
        for k, item in re.findall(r'\(h_(\w+) : (.*?)\)(?=\n| :)', body):
            r = parse_linear(item)
            if k == 'prev':
                test(r == prev, 'tail invocation')
                continue
            key = dict(conn='C', fit='F', stage='S', last='L', lasta='H')[k[:-1]]+k[-1]
            test(r == rows[key]*(2 if key[0] in 'CF' else 1), 'Lean hypothesis')
            got.add(key)
        rhs = parse_linear(body.rsplit(' :', 1)[1])
        if n == 5:
            keys = set(prices) if 'wall' in name else {s for s in prices if s[-1] == name[-1]}
            test(keys == got, 'Lean price support')
            if 'wall' in name:
                test(rhs == prev and rhs == 9659-19508*var('g'), 'final implication')
            else:
                prev = prev+sum((rows[k]*prices[k] for k in keys), Form())
                test(rhs == prev, 'partial identity')
        else:
            test(got == {'C1', 'F1', 'L1', 'C2', 'F2', 'S2'}, 'two-step support')
            want = Rat(n-1, n+3)
            test(rhs == want.numerator-want.denominator*var('g'), 'Lean wall')
    test('36 ≤ 8 + 3*9' in decl.pop('halfBlockedByShortAxis') and
         5*12 == 2*(36-6) and 12 == 2*6 and 48 == 4*12 == 36+12 and 36 == 4*9 > 8+3*9, 'integer example')
    tables = read_data((Path(__file__).parent/'verify_counter_audit.py').read_text())
    def triples(seq, denominator):
        test(len(seq) % 3 == 0, 'triples')
        return [tuple(Rat(v, denominator) for v in seq[i:i+3]) for i in range(0, len(seq), 3)]
    def groups(text):
        return [tuple(map(int, r.split(','))) for r in re.findall(r'⟨([0-9, ]+)⟩', text)]
    counts = []
    for tag in ('d4', 'd5', 'd5s', 'd6', 'd6s'):
        key = tag[:2]+('-straight' if tag.endswith('s') else '')
        for kind, folder, mode in [('chain', 'WIT', 1), ('optimum', 'OPT', 0)]:
            thm = decl.pop(tag+'_'+kind)
            n, straight, scale, vector, *top = tables[folder][key]
            H, g = scale, vector[0]
            test(thm.startswith(': chain %d %d %d %d %s none' % (n, H, g, mode, str(straight).lower())), 'witness coefficients')
            test([v for t in groups(thm) for v in t] == vector[1:], 'witness data')
            pts = triples(vector[1:], H)
            rate = alpha(Rat(g, H))
            test(rate == (tables['FLOOR'][key] if mode else top[0]), 'rate')
            test('%d*(%d - %d) = %d*(%d:Int)' % (rate.numerator, H, g, rate.denominator, H) in thm, 'rate equation')
            m = grade(n, half, Rat(g, H), pts, straight, mode)
            if mode:
                inc, chain = Rat(g, H), pts
                if tag == 'd6':
                    print('Supplied inclusive d6 minimum unweighted strict slack', m)
        block = code.split('def '+tag+'_blocks : List Block := [')[1].split('theorem')[0]
        tree = decl.pop(tag+'_tree')
        X, u, z = groups(tree)[0]
        cg = inc*X
        test(tree.startswith(': tree %d ⟨%d, %d, %d⟩ %d ' % (n, X, u, z, cg)), 'tree header')
        start = (X, u, z)
        lines = re.findall(r'⟨⟨([0-9, ]+)⟩, (\d+), (\d+), (true|false), (true|false), \[(.*?)\]⟩', block, re.S)
        test(len(lines) == len(chain)+1, 'block count')
        total = 0
        for j, line in enumerate(lines):
            end = tuple(map(int, line[0].split(',')))
            f, h = map(int, line[1:3])
            last = j == len(chain)
            test((line[4]=='true') == last and 2*f == 2*cg-X+start[0], 'linked width')
            if last:
                test(f == 0 and end[0] > 0, 'tail')
            else:
                test(tuple(Rat(v, X) for v in end) == chain[j] and 2*h == 2*cg-X+end[0], 'linked schedule')
            path = groups(line[-1])
            validate_levels(n, start, end, f, h, path, line[3]=='true', last)
            total += len(path)
            start = end
        counts.append(total)
    test(counts == [62, 88, 103, 154, 156] and not decl, 'theorem coverage')
    print('Lean source: 26 statements, partial sums, supplied rows and levels', *counts, 'total', sum(counts))
    for n, p, H, v, M, z in tables['HOLDER']:
        for scale, vec, strict in [(H, v, False), (M, z, True)]:
            g = Rat(vec[0], scale)
            pts = triples(vec[1:], scale)
            grade(n, p, g, pts, False, strict)
            test(g == (n-1)*p/(1+(n+1)*p)*(Rat(99, 100) if strict else 1), 'Holder table')
            if strict:
                interpolate(n, p, g, pts, False)
    print('All six supplied Holder witness pairs verified as literal data')


# Second derivatives along a specified line. Values and derivatives are exact.
class Jet:
    def __init__(self, x, d=0, dd=0):
        self.x, self.d, self.dd = map(Rat, (x, d, dd))

    def __add__(self, other):
        y = jet(other)
        return Jet(self.x+y.x, self.d+y.d, self.dd+y.dd)

    __radd__ = __add__

    def __neg__(self):
        return Jet(-self.x, -self.d, -self.dd)

    def __sub__(self, other):
        return self+(-other)

    def __rsub__(self, other):
        return other+(-self)

    def __mul__(self, other):
        y = jet(other)
        return Jet(self.x*y.x, self.d*y.x+self.x*y.d, self.dd*y.x+2*self.d*y.d+self.x*y.dd)

    __rmul__ = __mul__

    def __pow__(self, k):
        test(type(k) is int and (k >= 2 or self.x), 'jet exponent')
        return Jet(self.x**k, k*self.x**(k-1)*self.d,
                   k*self.x**(k-1)*self.dd + k*(k-1)*self.x**(k-2)*self.d**2)

    def __truediv__(self, other):
        return self*jet(other)**(-1)


def jet(x):
    return x if isinstance(x, Jet) else Jet(x)


def sigmoid(x, k):
    x = jet(x)
    if x.x <= 0 or x.x >= 1:
        return Jet(int(x.x >= 1))
    # regularized integer beta polynomial, derivative c*[x(1-x)]^(k-1)
    t = x.x
    c = k*comb(2*k-1, k)
    val = sum(comb(2*k-1, j)*t**j*(1-t)**(2*k-1-j) for j in range(k, 2*k))
    slope = c*(t*(1-t))**(k-1)
    second = c*(k-1)*(t*(1-t))**(k-2)*(1-2*t)
    return Jet(val, slope*x.d, slope*x.dd+second*x.d**2)


def pos(x, width):
    return x*sigmoid(jet(x)/width, 3)


def motion(t, start, end, width, advance=0):
    signs = [1 if end[i] > start[i] else -1 for i in range(2)]
    a, b = [abs(end[i]-start[i]) for i in range(2)]
    H = pos(-t, width)
    first = pos(a-pos(H-b, width), width)
    last = pos(b-H+advance, width)
    test(0 <= first.x <= a and 0 <= last.x <= b, 'segment range')
    test(not last.x or first.x == a, 'simultaneous motion')
    pt = [start[0]+signs[0]*first]+[s+last*(e-s)/b for e, s in zip(end[1:], start[1:])]
    test(sum(q.d**2 for q in pt) <= (63 if last.x else 27)**2, 'speed')
    test(sum(q.dd**2 for q in pt)*width**2 <= 10000**2, 'acceleration')
    if first.x and not last.x:
        test(abs(pt[0].x-end[0]+signs[0]*(H.x-b)) <= 2*width, 'leg one recovery')
    if last.x:
        test(abs(pt[1].x-end[1]+signs[1]*H.x) <= width, 'leg two recovery')
    return pt


def calc_field(A, diff, D, t):
    Z = 1+D*sum(h**2 for h in diff)
    test(A.x > 0 and Z.x >= 1, 'local depth')
    U = A-(A-Z)**3/A**2 if Z.x < A.x else A
    test(min(A.x, Z.x) <= U.x <= min(A.x, 3*Z.x), 'cubic')
    return U-t


def root_with_value(j, z):
    test(j.x == z*z and z > 0, 'exact radical')
    deriv = j.d/(2*z)
    return Jet(z, deriv, (j.dd-2*deriv**2)/(2*z))


def collar(n, incoming, offset, radius):
    # A full-short-axis slice of a real platform. For r^2+c^2=L^2 choose
    # r+c^2/(2b)=b/2 and L=b-r. Other spatial components vanish on this slice.
    D, W, V = 2**26, 256, 512
    X, Y = 1+63*D, 1+3*D
    q = pos(Jet(-offset, -1)/V, 1) if incoming else Jet(0)
    lam = Jet(0)
    if 1 < q.x < 2:
        lam = ((q-1)*(2-q))**5/1000
    c = lam+Rat(2, 1024*V)
    b = radius if radius else c.x
    r = (b-c.x**2/b)/2
    z = r*W
    # Set time relative to the start of the departure clock. Retain its
    # exact jets even if the sample falls inside the first smoothing.
    if incoming:
        axis = Jet(0)
        elapsed = 0
    else:
        elapsed = max(0, round(z)-4)
        clock = Jet(-16380-65536+elapsed, 1)
        axis = motion(clock, (4, 0), (16384, 65536), 8)[0]
        test(axis.x == 4+pos(Jet(elapsed), 8).x, 'departure epoch')
    grad = []
    for dt, dz in ((1, 0), (0, 1), (1, 1)):
        tc = Jet(offset, dt)
        a = Jet(r, Rat(dz, W))
        u = Jet(q.x, dt*q.d, dt*q.dd)
        ell = Jet(c.x, dt*c.d, dt*c.dd)
        dist = root_with_value(a**2+ell**2, b-r)
        P = (2*X-Y)*sigmoid(2-u-dist, 6)
        test(0 <= P.x <= 2*X-Y and abs(P.dd) <= Rat(10**8*X,W**2), 'wall smoothness')
        if not incoming:
            test(P.d <= 0, 'outward sign')
        delta = tc if incoming else tc+Y+2**18-2*V+clock.x
        A = 2*X+2*delta-P
        F = calc_field(A, [Jet(z-axis.x, dz-axis.d*dt, -axis.dd*dt*dt)]+[Jet(0)]*(n-1), D, tc)
        test(abs(F.dd) <= 10**7*D, 'collar curvature')
        grad.append(F.d)
    test(grad[2] == grad[0]+grad[1], 'directional consistency')
    test(grad[0]**2+grad[1]**2 > Rat(1, 256)**2, 'collar gradient')


def spacing(start, end, W, gap, width):
    test(abs(end[0]-start[0]) > 4*W, 'adjacent supports')
    test(gap >= sum(abs(end[j]-start[j]) for j in range(2))+4*W+4*width, 'gap reserve')


def tubes():
    D, w = 2**26, 8
    X = 1+63*D
    for n in (2, 4, 5):
        samples = 0
        for reverse in (1, -1):
            v = tuple(reverse*x for x in (4, 0, *([0]*(n-2))))
            end = tuple(reverse*x for x in (16384, 65536, *([32768]*(n-2))))
            spacing(v, end, 512, 2**18, w)
            a, b = (abs(end[j]-v[j]) for j in range(2))
            for knot in (a+b, a+b-256, b, b-1024, 0):
                for step in range(-10, 11):
                    time = Jet(-knot+step, 1)
                    curve = motion(time, v, end, w)
                    if step == 0 and knot in (a+b, b, 0):
                        test(all(q.d == q.dd == 0 for q in curve), 'junction jets')
                    if knot in (a+b, a+b-256):
                        continue
                    test(abs(curve[0].x) > 2*256+4*w, 'second leg clearance')
                    for h in (0, 1, 7, 8, 9, 11, 12, 32):
                        # Inside, at and outside the well. This part of the
                        # path is clear of the old platform. No new front yet.
                        dep = [Jet((h if j == 0 else 0), -q.d, -q.dd) for j, q in enumerate(curve)]
                        F = calc_field(Jet(X, 2), dep, D, time)
                        radial = calc_field(Jet(X), [Jet(h, 1)], D, Jet(0))
                        test(F.d**2+radial.d**2 > Rat(1, 256)**2, 'tube gradient')
                        test(abs(F.dd) < D*10**7 and abs(radial.dd) < D*10**7, 'tube curvature')
                        samples += 1
        for arrival in (False, True):
            for t in ((-1024, -1023, -800, -640, -513, -512, -511, -410, -64, 0) if arrival else (0,)):
                for r in (0, Rat(1, 64), Rat(1, 16), half, 1, 2, Rat(5, 2), 3, 4, 5):
                    collar(n, arrival, t, Rat(r))
                    samples += 1
        print('R^%d exact tube and collar samples=%d; both signs, knot jets, walls, clearance' % (n+1, samples))
    attack('geometry', 'gap reserve', spacing, v, end, 512, 100, w)
    attack('geometry', 'adjacent supports', spacing, v, end, 8192, 2**19, w)
    attack('geometry', 'simultaneous motion', motion, Jet(-b-1, 1), v, end, w, 3)
    # Same time and center, two different remaining long lengths.
    z = [motion(Jet(-300, 1), (0, 0), dest, 1) for dest in ((240, 120), (200, 160))]
    test([q.x for q in z[0]] == [q.x for q in z[1]] == [60, 0], 'unconditioned ambiguity')
    print('Leg 1 ambiguity before short-coordinate conditioning: L2=120 or 160 at identical center')


def fibers():
    # Count observations on a scaled integer lattice, using both smoothings.
    # Enumerate the transverse coordinate kernel separately, then tensor.
    axes = list(product(range(3), range(4), range(9, 14), range(20, 29)))
    peak = Counter()
    cases = Counter()
    # Direct quintic evaluation for nested unit-width positive parts.
    def smooth(v):
        if v <= 0:
            return Rat(0)
        if v >= 1:
            return v
        return v**4*(10-15*v+6*v*v)
    for tick in range(0, 84, 3):
        h = smooth(Rat(tick, 2))
        bins = Counter()
        for v1, v2, y1, y2 in axes:
            l = y2-v2
            r = smooth(y1-v1-smooth(h-l))
            s = smooth(l-h)
            if not r:
                continue
            leg = 2 if s else 1
            key = (leg, (v1+r)//1, (v2+s)//1)
            bins[key] += 1
            cases[leg] += 1
        for (leg, _, _), amount in bins.items():
            peak[leg] = max(peak[leg], amount)
    test(all(cases[i] for i in (1, 2)), 'two legs sampled')
    test(peak[1]*4*9 <= 5*len(axes) and peak[2]*5*9 <= 3*len(axes), 'lattice masses')
    for lam in (Rat(j, 32) for j in range(33)):
        hist = Counter(((1-lam)*x+lam*y)//1 for x, y in product(range(4), range(12)))
        test(max(hist.values()) <= 2*12, 'off-axis density')
    print('Lattice peak masses (two longitudinal coordinates):', Rat(peak[1], len(axes)), Rat(peak[2], len(axes)))


def older_identities():
    # Auxiliary algebra cited in sections 1 and 2 of the manuscript.
    for n in range(2, 31):
        B = n-1
        y = Rat(B-1, B)
        c = Rat(B, n)
        g, u, v, t, m, r, o, j, k = map(var, 'guvtmrojk')
        eight = (u+B*v-n*g-t)+(t-u)+B*(m-v)+c*(n*(r-m)-1)+B*(o-r)+c*(n*(j-o)-k)+c*(k-1)+B*(1-j)
        test(eight == B*(1-Rat(2, n))-n*g, 'eight rows')
        T = c*c
        f, z = var('f'), var('z')
        for p in (half, Rat(3, 5), Rat(2, 3), Rat(9, 10)):
            D = p+T*(1-y)
            price = 1-T/D
            if price >= 0:
                mix = price*(B*v+u-n*g-t+t-u)+c*(B*t-n*v)
                mix += (1-price)*(B*z+k-n*f-j+j-k+c*(n*v-t-n*z)+n*(f-g+p*(1-t)))
                test(mix == n*(p*T/D-g), 'round identity')
        if n >= 3:
            x, X, A, V, a = map(var, 'xXAVa')
            m = 1-y/B
            b = (B-y)*y/n
            test(n*b == B-1-y*y, 'threshold')
            def potential(left, volume, right):
                return m*((B-1)*left-volume)+y*(B*right-volume)
            delta = n*(b*X-f)+potential(x, V, t)-potential(X, A, x)
            test(delta == (A-a-n*f)+(a+(B-1)*t-V)+y**2*(A-x-V), 'potential')
        if n in (4, 5, 6, 7):
            for p, expected in {
                4: [(half, (921600, 534503)), (Rat(3, 5), (52715520, 29488483)), (Rat(2, 3), (2285568, 1253221))],
                5: [(half, (33920000, 17279947)), (Rat(3, 5), (39040000, 19071451)), (Rat(2, 3), (382080000, 182391443))],
                6: [(Rat(3, 5), (12787200, 5529563)), (Rat(2, 3), (15681600, 6609479))],
                7: [(Rat(2, 3), (1100848896, 414890213))]}[n]:
                T = (B-y)/n
                test(alpha(p*T/(p+T-b)+(p-b)/(64*n**3)) == Rat(*expected), 'earlier rates')
            if n == 5:
                bound = (16*n+2*B*B*y**32)/(32*n+Rat(n*n, B)*(half-b))
                test(bound < Rat(2499, 5000), 'prefix corollary')
            if n == 6:
                test(y*c*c < Rat(39, 70) < b, '31/39 threshold')
    for n in range(5, 81):
        k = 3*n-4
        eta = Rat(1, k**3)
        b = 1-Rat(3, k)
        g = 1-Rat(3, n)
        test((2-b)*g-b*b == -Rat(12, n*k*k), 'paper Hessian')
        test(n*g-(n-1)*b*b == -Rat(3*n-1, k*k), 'paper exit')
        stage = 1-n*b*(1-b-eta)
        test(stage == -Rat(3*n-16, k*k)+n*b*eta and ((stage < -eta) == (n >= 6)), 'paper stage')
    print('Auxiliary arithmetic: eight-price, round, potential, prefix, 9 prior rates and paper scale differences OK')


def pointer_models():
    # Induction check using all ordered full binary trees of 2..6 leaves.
    # A scan token names a node and a time slot. Hits are allowed to depend
    # on every still-fresh bit, including the current exit and next entrance.
    def shapes(k):
        if k == 1:
            yield ()
        for split in range(1, k):
            for left in shapes(split):
                for right in shapes(k-split):
                    yield left, right
    total = 0
    for size in range(2, 7):
        for shape in shapes(size):
            def descend(node, start):
                nonlocal total
                if not node:
                    return start+1
                mid = descend(node[0], start)
                stop = descend(node[1], mid)
                for m in range(start, stop):
                    # Dates are represented by cuts: an exit with cut i is
                    # known from the start of leaf i onward (zero-based).
                    cut = mid if m < mid else stop
                    for kind, known, fresh, jump in [('connection', start if m < mid else mid, (cut, cut), cut),
                                                   ('future', start, (mid, stop, stop), stop)]:
                        if kind == 'future' and m >= mid:
                            continue
                        test(known <= m < min(fresh), 'adapted draws')
                        for target in range(m+1, size):
                            if max(fresh) > target:
                                test(jump > target and known <= target, 'simulated miss or covered jump')
                            total += 1
                return stop
            test(descend(shape, 0) == size, 'leaf count')
    # A miss is information. The real second pointer is reached only when
    # bit b=1, while its unconditional candidate guesses 1 on both outcomes.
    test([b for b in (0, 1) if b != 0] == [1] and sum(b == 1 for b in (0, 1)) == 1, 'selection bias')
    test(Rat(1, 8)+Rat(1, 16) == Rat(3, 16) and 2*Rat(3, 16) < half, 'output budget')
    print('Pointer/target cases on ordered binary trees:', total, 'including leg-only jumps')


def inputs():
    for node in ast.walk(ast.parse(Path(__file__).read_text())):
        if isinstance(node, ast.Assert):
            raise Fault('removable test')
        if isinstance(node, ast.Constant) and type(node.value) not in (type(None), str, int, bool):
            raise Fault('inexact constant')
    print('Source lint: zero bare asserts, zero inexact constants. Exact arithmetic only.')


def main():
    inputs()
    prices = audit_walls()
    one_block()
    frontier()
    check_lean(prices)
    older_identities()
    tubes()
    fibers()
    pointer_models()
    for k in (3, 6):
        for i in range(101):
            x = Rat(i, 100)
            s = sigmoid(Jet(x, 1), k)
            test(0 <= s.x <= 1 and s.d >= 0, 'smoothstep')
            if k == 3:
                test(1-s.x == (1-x)**3*(1+3*x+6*x*x) and s.d**2 <= 90*(1-s.x), 'quintic')
                test(pos(Jet(x, 1), 1).d <= 3, 'speed factor')
            if i in (0, 100):
                test(s.d == s.dd == 0, 'endpoint jets')
    test(1+63**2 < 64**2 and Rat(24*4, 3*256) < Rat(1, 3) and 17*512**2 < 4096**2, 'guard constants')
    test(sum(kills.values()) >= 30, 'coverage')
    test(sum(kills.values()) == 50, "mutation inventory")
    print("Mutations rejected:", sum(kills.values()), "of 50", dict(kills))
    print('PASS', checks, 'exact tests. Finite models do not certify the continuum arguments.')


if __name__ == '__main__':
    main()
