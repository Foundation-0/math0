#!/usr/bin/env python3
"""Independent exact-integer / exact-rational verifier for the VPVNP + BSS wall.

No floating-point arithmetic is used anywhere.  Every arithmetic object is a
Python int, a fractions.Fraction, or a dictionary representing an exact
multivariate polynomial over Z (or over F_2 when mod=2 is supplied).

The CNF -> directed Hamiltonian cycle reduction is verified independently:
`cnfToDGraph` reimplements the exact vertex set (`hcVerts`) and edge relation
(`hcEdge`) from `VPVNP/HamiltonianProjection.lean`, and a brute-force DFS
Hamiltonian-cycle enumerator (backtracking from vertex 0, no shortcuts) checks
SAT <-> exists-HC on four concrete formulas.
"""

from fractions import Fraction
import itertools

CHECKS = 0


def require(condition, message):
    global CHECKS
    CHECKS += 1
    if not condition:
        raise RuntimeError("verification failure: " + message)


# ---------------------------------------------------------------------------
# Exact multivariate polynomials with monomials as sorted tuples of names.
# ---------------------------------------------------------------------------

def poly_clean(p, mod=None):
    out = {}
    for mono, coeff in p.items():
        c = coeff % mod if mod is not None else coeff
        if c != 0:
            out[mono] = c
    return out


def poly_add(p, q, mod=None):
    out = dict(p)
    for mono, coeff in q.items():
        out[mono] = out.get(mono, 0) + coeff
    return poly_clean(out, mod)


def poly_mul(p, q, mod=None):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            mono = tuple(sorted(m1 + m2))
            out[mono] = out.get(mono, 0) + c1 * c2
    return poly_clean(out, mod)


def poly_const(c, mod=None):
    return poly_clean({(): c}, mod)


def poly_var(name):
    return {(name,): 1}


def poly_mod(p, mod):
    return poly_clean(p, mod)


def poly_eval(p, values):
    total = 0
    for mono, coeff in p.items():
        term = coeff
        for name in mono:
            term *= values[name]
        total += term
    return total


# ---------------------------------------------------------------------------
# CNF syntax, semantics, Tseitin gates, and occurrence splitting.
# Literals are pairs (var, positive?) with positive? True for x and False for ~x.
# ---------------------------------------------------------------------------

def lit_eval(assign, lit):
    v, positive = lit
    value = assign.get(v, False)
    return value if positive else (not value)


def clause_eval(assign, clause):
    return any(lit_eval(assign, lit) for lit in clause)


def cnf_eval(assign, cnf):
    return all(clause_eval(assign, clause) for clause in cnf)


def all_assignments(variables):
    ordered = list(variables)
    for bits in itertools.product((False, True), repeat=len(ordered)):
        yield dict(zip(ordered, bits))


def weighted_poly(cnf, variables, mod=None):
    result = {}
    for assign in all_assignments(variables):
        if cnf_eval(assign, cnf):
            mono = tuple(sorted(v for v in variables if assign[v]))
            result[mono] = result.get(mono, 0) + 1
    return poly_clean(result, mod)


def and_clauses(z, x, y):
    return [
        [(z, False), (x, True)],
        [(z, False), (y, True)],
        [(z, True), (x, False), (y, False)],
    ]


def or_clauses(z, x, y):
    return [
        [(x, False), (z, True)],
        [(y, False), (z, True)],
        [(x, True), (y, True), (z, False)],
    ]


def eq_clauses(z, x):
    return [[(z, False), (x, True)], [(z, True), (x, False)]]


def clause_vars(cnf):
    return [v for clause in cnf for (v, _positive) in clause]


def formula_vars(cnf):
    seen = []
    for v in clause_vars(cnf):
        if v not in seen:
            seen.append(v)
    return seen


def occurrence_count(cnf, var):
    return sum(1 for clause in cnf for (v, _positive) in clause if v == var)


def max_clause_width(cnf):
    return max((len(clause) for clause in cnf), default=0)


def split_lit(k, lit):
    v, positive = lit
    return ((v, k), positive)


def split_clause_aux(cnt, clause):
    cnt2 = dict(cnt)
    out = []
    for (v, positive) in clause:
        k = cnt2.get(v, 0)
        out.append(split_lit(k, (v, positive)))
        cnt2[v] = k + 1
    return out, cnt2


def split_body_aux(cnt, cnf):
    cnt2 = dict(cnt)
    out = []
    for clause in cnf:
        new_clause, cnt2 = split_clause_aux(cnt2, clause)
        out.append(new_clause)
    return out


def cycle_tail(first, prev, rest):
    if not rest:
        return [(prev, first)]
    z = rest[0]
    zs = rest[1:]
    return [(prev, z)] + cycle_tail(first, z, zs)


def cycle_edges(cyc):
    if len(cyc) == 0:
        return []
    if len(cyc) == 1:
        return []
    x = cyc[0]
    y = cyc[1]
    rest = cyc[2:]
    return [(x, y)] + cycle_tail(x, y, rest)


def cycle_clauses_for(cnf, v):
    r = occurrence_count(cnf, v)
    copies = [(v, k) for k in range(r)]
    return [
        [(p1, False), (p2, True)]
        for (p1, p2) in cycle_edges(copies)
    ]


def split_cnf(cnf):
    body = split_body_aux({}, cnf)
    cycles = []
    for v in formula_vars(cnf):
        cycles.extend(cycle_clauses_for(cnf, v))
    return body + cycles


def lift_assign(assign, split_vars):
    return {(v, k): assign[v] for (v, k) in split_vars}


def split_variables(cnf):
    return sorted({v for clause in split_cnf(cnf) for (v, _positive) in clause})


def split_var_occurrences(split_formula):
    counts = {}
    for clause in split_formula:
        for (v, _positive) in clause:
            counts[v] = counts.get(v, 0) + 1
    return counts


# ---------------------------------------------------------------------------
# Directed graph Hamiltonian-cycle polynomial.
# ---------------------------------------------------------------------------

def is_ham_cycle(graph_verts, graph_edges, cyc):
    if len(cyc) < 2:
        return False
    if len(set(cyc)) != len(cyc):
        return False
    if any(x not in graph_verts for x in cyc):
        return False
    if any(x not in cyc for x in graph_verts):
        return False
    return all(e in graph_edges for e in cycle_edges(cyc))


def edge_weight_poly(edge_set, weights, edge, mod=None):
    if edge not in edge_set:
        return poly_const(0, mod)
    return weights.get(edge, poly_const(1, mod))


def cycle_weight_poly(edge_set, weights, cyc, mod=None):
    result = poly_const(1, mod)
    for edge in cycle_edges(cyc):
        result = poly_mul(result, edge_weight_poly(edge_set, weights, edge, mod), mod)
    return result


def hc_poly(graph_verts, graph_edges, weights, cycles, mod=None):
    total = poly_const(0, mod)
    for cyc in cycles:
        if is_ham_cycle(graph_verts, graph_edges, cyc):
            total = poly_add(
                total, cycle_weight_poly(graph_edges, weights, cyc, mod), mod
            )
    return total


def hamiltonian_cycles(verts, edge_set):
    """Enumerate all directed Hamiltonian cycles fixing verts[0] as start."""
    ordered = list(verts)
    start = ordered[0]
    rest = ordered[1:]
    out = []
    for perm in itertools.permutations(rest):
        cyc = [start] + list(perm)
        if is_ham_cycle(set(ordered), edge_set, cyc):
            out.append(cyc)
    return out


# ---------------------------------------------------------------------------
# Independent ground-truth cnfToDGraph (matches VPVNP/HamiltonianProjection.lean)
# ---------------------------------------------------------------------------
# Vertex encoding: ('spine', i), ('corr', i, k), ('clause', j)
# Edge relation follows hcEdge in HamiltonianProjection.lean exactly.

def clause_at(cnf, j):
    """Clause j of the CNF (empty list if out of range), matching Lean's clauseAt."""
    if j < len(cnf):
        return cnf[j]
    return []


def hc_verts(n, m):
    """Vertex list matching Lean's hcVerts n m."""
    verts = []
    for i in range(n):
        verts.append(('spine', i))
    for i in range(n):
        for k in range(3 * m + 3):
            verts.append(('corr', i, k))
    for j in range(m):
        verts.append(('clause', j))
    return verts


def hc_edge(n, cnf, u, v):
    """Directed edge relation matching Lean's hcEdge n Phi exactly."""
    m = len(cnf)
    L = 3 * m + 2

    # spine i -> corr i' k
    if u[0] == 'spine' and v[0] == 'corr':
        i = u[1]
        i2, k = v[1], v[2]
        return (i2 == i and i < n and (k == 0 or k == L))

    # corr i k -> spine i'
    if u[0] == 'corr' and v[0] == 'spine':
        i, k = u[1], u[2]
        i2 = v[1]
        return (i < n and (k == 0 or k == L) and i2 == (i + 1) % n)

    # corr i k -> corr i' k'
    if u[0] == 'corr' and v[0] == 'corr':
        i, k = u[1], u[2]
        i2, k2 = v[1], v[2]
        return (i2 == i and i < n and
                ((k2 == k + 1 and k < L) or (k == k2 + 1 and k2 < L)))

    # corr i k -> clause j
    if u[0] == 'corr' and v[0] == 'clause':
        i, k = u[1], u[2]
        j = v[1]
        if not (i < n and j < m):
            return False
        C = clause_at(cnf, j)
        has_pos = any(lit[0] == i and lit[1] for lit in C)
        has_neg = any(lit[0] == i and not lit[1] for lit in C)
        return ((k == 3 * j + 2 and has_pos) or
                (k == 3 * j + 3 and has_neg))

    # clause j -> corr i k
    if u[0] == 'clause' and v[0] == 'corr':
        j = u[1]
        i, k = v[1], v[2]
        if not (i < n and j < m):
            return False
        C = clause_at(cnf, j)
        has_pos = any(lit[0] == i and lit[1] for lit in C)
        has_neg = any(lit[0] == i and not lit[1] for lit in C)
        return ((k == 3 * j + 3 and has_pos) or
                (k == 3 * j + 2 and has_neg))

    return False


def cnf_to_dgraph(n, cnf):
    """Build (verts, edges) for the CNF -> directed HC reduction graph."""
    m = len(cnf)
    verts = hc_verts(n, m)
    vset = set(verts)
    edges = set()
    for u in verts:
        for v in verts:
            if hc_edge(n, cnf, u, v):
                edges.add((u, v))
    return verts, vset, edges


def brute_force_hc(verts, edges):
    """Brute-force directed Hamiltonian-cycle enumerator.

    Backtracking DFS from verts[0] (the first spine vertex).  No shortcuts:
    every vertex must be visited exactly once and every step must be an edge.
    Returns a list of cycles, each a list of vertices starting at verts[0].
    """
    if not verts:
        return []
    start = verts[0]
    target_count = len(verts)
    results = []

    def dfs(path, visited):
        if len(path) == target_count:
            # Check the wrap-around edge back to start.
            if (path[-1], start) in edges:
                results.append(list(path))
            return
        current = path[-1]
        for nxt in verts:
            if nxt not in visited and (current, nxt) in edges:
                visited.add(nxt)
                path.append(nxt)
                dfs(path, visited)
                path.pop()
                visited.remove(nxt)

    dfs([start], {start})
    return results


def extract_assign_from_cycle(cycle, n):
    """Read off the assignment from a Hamiltonian cycle.

    Variable i is true iff the successor of corr i 1 is corr i 2
    (left-to-right corridor traversal), matching Lean's extractAssign.
    """
    assign = {}
    for i in range(n):
        corr_i_1 = ('corr', i, 1)
        corr_i_2 = ('corr', i, 2)
        # Find corr i 1 in the cycle and check its successor.
        for idx, v in enumerate(cycle):
            if v == corr_i_1:
                succ = cycle[(idx + 1) % len(cycle)]
                assign[i] = (succ == corr_i_2)
                break
        else:
            assign[i] = False
    return assign


# ---------------------------------------------------------------------------
# Exact permanent and determinant.
# ---------------------------------------------------------------------------

def permanent(matrix):
    n = len(matrix)
    total = 0
    for perm in itertools.permutations(range(n)):
        term = 1
        for i in range(n):
            term *= matrix[i][perm[i]]
        total += term
    return total


def permutation_sign(perm):
    inversions = 0
    for i in range(len(perm)):
        for j in range(i + 1, len(perm)):
            if perm[i] > perm[j]:
                inversions += 1
    return -1 if inversions % 2 else 1


def determinant(matrix):
    n = len(matrix)
    total = 0
    for perm in itertools.permutations(range(n)):
        term = permutation_sign(perm)
        for i in range(n):
            term *= matrix[i][perm[i]]
        total += term
    return total


# ---------------------------------------------------------------------------
# Verification blocks.
# ---------------------------------------------------------------------------

def verify_gates():
    variables = ["z", "x", "y"]
    for assign in all_assignments(variables):
        z = assign["z"]
        x = assign["x"]
        y = assign["y"]
        require(cnf_eval(assign, and_clauses("z", "x", "y")) == (z == (x and y)),
                "andClauses truth table")
        require(cnf_eval(assign, or_clauses("z", "x", "y")) == (z == (x or y)),
                "orClauses truth table")
    for assign in all_assignments(["z", "x"]):
        z = assign["z"]
        x = assign["x"]
        require(cnf_eval(assign, eq_clauses("z", "x")) == (z == x),
                "eqClauses truth table")
    return 3


def verify_cnf_projection():
    formulas = [
        [[(0, True), (1, True)], [(0, False), (1, True)]],
        [[(0, True), (1, True), (2, True)],
         [(0, False), (1, True)],
         [(2, False), (1, False)]],
        [[(0, True)], [(0, False)]],
        [[(0, True), (1, False)], [(0, False), (1, True)],
         [(1, True), (2, False)], [(2, True), (0, False)]],
    ]
    checked = 0
    for cnf in formulas:
        require(max_clause_width(cnf) <= 3, "input formula is 3-CNF")
        variables = formula_vars(cnf)
        split = split_cnf(cnf)
        split_vars = split_variables(cnf)
        occ = split_var_occurrences(split)
        require(all(c <= 3 for c in occ.values()),
                "split formula occurrence bound <= 3")
        require(len(split) >= len(cnf), "split includes body clauses")
        for assign in all_assignments(variables):
            require(cnf_eval(assign, cnf) ==
                    cnf_eval(lift_assign(assign, split_vars), split),
                    "splitCNF preserves satisfaction on lifted assignments")
            checked += 1
        for mod in (None, 2):
            original_poly = weighted_poly(cnf, variables, mod)
            split_poly = {}
            for assign in all_assignments(split_vars):
                if cnf_eval(assign, split):
                    if mod is None:
                        require(all(assign[v] == assign[(v[0], 0)]
                                    for v in split_vars),
                                "satisfying split assignment is copy-constant")
                        checked += 1
                    key = tuple(sorted({v[0] for v in split_vars if assign[v]}))
                    split_poly[key] = split_poly.get(key, 0) + 1
            split_poly = poly_clean(split_poly, mod)
            require(split_poly == original_poly,
                    "splitCNF preserves weighted polynomial over Z and F2")
            checked += 1
    return checked, len(formulas)


def verify_graph_projection():
    """Directed cycle polynomials on complete and edge-restricted graphs.

    The circular CNF-to-HC check (constructing a graph from the union of
    candidate cycles) has been removed.  The real reduction is verified
    independently in verify_cnf_to_dgraph below.
    """
    checked = 0
    # Complete K3 and K4 cycle polynomials with symbolic edge weights.
    verts3 = [0, 1, 2]
    edges3 = {(i, j) for i in verts3 for j in verts3 if i != j}
    weights3 = {(i, j): poly_var("w%d%d" % (i, j)) for (i, j) in edges3}
    cycles3 = [[0, 1, 2], [0, 2, 1]]
    got3 = hc_poly(verts3, edges3, weights3, cycles3)
    exp3 = poly_add(
        poly_mul(poly_mul(poly_var("w01"), poly_var("w12")), poly_var("w20")),
        poly_mul(poly_mul(poly_var("w02"), poly_var("w21")), poly_var("w10")),
    )
    require(got3 == exp3, "hcPolyOn K3 exact formula")
    checked += 1

    verts4 = [0, 1, 2, 3]
    edges4 = {(i, j) for i in verts4 for j in verts4 if i != j}
    weights4 = {(i, j): poly_var("w%d%d" % (i, j)) for (i, j) in edges4}
    cycles4 = [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3],
               [0, 2, 3, 1], [0, 3, 1, 2], [0, 3, 2, 1]]
    got4 = hc_poly(verts4, edges4, weights4, cycles4)
    exp4_terms = [
        [("w01", "w12", "w23", "w30")],
        [("w01", "w13", "w32", "w20")],
        [("w02", "w21", "w13", "w30")],
        [("w02", "w23", "w31", "w10")],
        [("w03", "w31", "w12", "w20")],
        [("w03", "w32", "w21", "w10")],
    ]
    exp4 = {}
    for term in exp4_terms:
        mono = tuple(sorted(term[0]))
        exp4[mono] = exp4.get(mono, 0) + 1
    require(got4 == poly_clean(exp4), "hcPolyOn K4 exact formula")
    require(len(got4) == 6, "K4 has six Hamiltonian cycles")
    checked += 2

    # Non-complete edge-restricted K4 minus directed edge (0,1).
    edges4r = set(edges4) - {(0, 1)}
    weights4r = {(i, j): poly_var("w%d%d" % (i, j)) for (i, j) in edges4r}
    got4r = hc_poly(verts4, edges4r, weights4r, cycles4)
    expected_keys = {
        tuple(sorted(("w02", "w21", "w13", "w30"))),
        tuple(sorted(("w02", "w23", "w31", "w10"))),
        tuple(sorted(("w03", "w31", "w12", "w20"))),
        tuple(sorted(("w03", "w32", "w21", "w10"))),
    }
    require(set(got4r.keys()) == expected_keys, "edge-restricted K4 exact cycles")
    require(len(got4r) == 4, "edge-restricted K4 has four cycles")
    require(len(edges4r) < len(edges4), "edge-restricted graph is non-complete")
    checked += 2

    # A graph with no directed Hamiltonian cycle evaluates to zero.
    edges_none = {(0, 1), (1, 2), (0, 2)}
    got_none = hc_poly([0, 1, 2], edges_none,
                       {e: poly_const(1) for e in edges_none}, cycles3)
    require(got_none == {}, "graph without Hamiltonian cycle has zero polynomial")
    checked += 1
    return checked


def verify_cnf_to_dgraph():
    """Independent verification of the cnfToDGraph reduction.

    Tests SAT <-> exists-HC on four concrete formulas using the ground-truth
    cnfToDGraph implementation and a brute-force DFS Hamiltonian-cycle
    enumerator.  Also checks that every enumerated HC extracts a valid
    satisfying assignment.
    """
    checked = 0

    # --- n=1, 1-clause SAT: [[+0]] ---
    # 8 vertices: 1 spine + 1*(3*1+3)=6 corr + 1 clause
    cnf_sat1 = [[(0, True)]]
    verts, vset, edges = cnf_to_dgraph(1, cnf_sat1)
    require(len(verts) == 8, "n=1,m=1 graph has 8 vertices")
    hcs = brute_force_hc(verts, edges)
    require(len(hcs) >= 1, "SAT formula [[+0]] has at least one directed HC")
    # Every HC extracts x0 = True.
    for cyc in hcs:
        assign = extract_assign_from_cycle(cyc, 1)
        require(assign[0] is True, "HC for [[+0]] extracts x0=True")
        require(cnf_eval(assign, cnf_sat1), "extracted assignment satisfies [[+0]]")
        checked += 1
    checked += 2

    # --- n=1, 2-clause UNSAT: [[+0], [-0]] ---
    # 12 vertices: 1 spine + 1*(3*2+3)=9 corr + 2 clause
    cnf_unsat1 = [[(0, True)], [(0, False)]]
    verts, vset, edges = cnf_to_dgraph(1, cnf_unsat1)
    require(len(verts) == 12, "n=1,m=2 graph has 12 vertices")
    hcs = brute_force_hc(verts, edges)
    require(len(hcs) == 0, "UNSAT formula [[+0],[-0]] has ZERO directed HCs")
    checked += 2

    # --- n=2, 2-clause SAT: [[+0,+1],[-0,+1]] ---
    # 2 spine + 2*(3*2+3)=18 corr + 2 clause = 22 vertices
    cnf_sat2 = [[(0, True), (1, True)], [(0, False), (1, True)]]
    verts, vset, edges = cnf_to_dgraph(2, cnf_sat2)
    require(len(verts) == 22, "n=2,m=2 graph has 22 vertices")
    hcs = brute_force_hc(verts, edges)
    require(len(hcs) >= 1, "SAT formula [[+0,+1],[-0,+1]] has at least one HC")
    # Every enumerated HC extracts a valid satisfying assignment.
    for cyc in hcs:
        assign = extract_assign_from_cycle(cyc, 2)
        require(cnf_eval(assign, cnf_sat2),
                "HC extracts a satisfying assignment of [[+0,+1],[-0,+1]]")
        checked += 1
    # Also verify SAT <-> exists HC by brute-force over all assignments.
    sat_assignments = [a for a in all_assignments([0, 1]) if cnf_eval(a, cnf_sat2)]
    require(len(sat_assignments) >= 1, "CNF [[+0,+1],[-0,+1]] is satisfiable")
    require(len(hcs) >= 1, "exists HC iff SAT (forward direction)")
    checked += 2

    # --- n=2, 3-clause UNSAT: [[+0], [-0,+1], [-1]] ---
    # 2 spine + 2*(3*3+3)=24 corr + 3 clause = 29 vertices
    cnf_unsat2 = [[(0, True)], [(0, False), (1, True)], [(1, False)]]
    verts, vset, edges = cnf_to_dgraph(2, cnf_unsat2)
    require(len(verts) == 29, "n=2,m=3 graph has 29 vertices")
    hcs = brute_force_hc(verts, edges)
    require(len(hcs) == 0, "UNSAT formula [[+0],[-0,+1],[-1]] has ZERO directed HCs")
    checked += 2

    return checked


def verify_cycle_covers():
    """Verify n=3 and n=4 cycle-cover decompositions with exact arithmetic.

    perm3_cycle_cover, det3_cycle_cover, perm4_eq_hcPolyOn_K4_add,
    det4_eq_neg_hcPolyOn_K4_add -- all using exact int / Fraction arithmetic.
    """
    checked = 0

    # --- n=3: perm3_cycle_cover and det3_cycle_cover ---
    # For a symbolic 3x3 matrix A, the permanent splits as:
    #   identity cover + (fixed point + 2-cycle covers) + hcPolyOn K3
    # We verify this as an integer identity on a concrete matrix.
    A3 = [[2, 3, 5], [7, 11, 13], [17, 19, 23]]

    # perm3M: sum over all 6 permutations
    perm3_val = permanent(A3)

    # Identity cover: A00 * A11 * A22
    identity = A3[0][0] * A3[1][1] * A3[2][2]
    # Three covers by a fixed point and a 2-cycle:
    #   A00 * A12 * A21  (fix 0, swap 1<->2)
    #   A01 * A10 * A22  (fix 2, swap 0<->1)
    #   A02 * A11 * A20  (fix 1, swap 0<->2)
    two_cycle_covers = (A3[0][0] * A3[1][2] * A3[2][1] +
                        A3[0][1] * A3[1][0] * A3[2][2] +
                        A3[0][2] * A3[1][1] * A3[2][0])
    # hcPolyOn K3: the two directed Hamiltonian 3-cycles
    #   0->1->2->0: A01 * A12 * A20
    #   0->2->1->0: A02 * A21 * A10
    hc_k3 = A3[0][1] * A3[1][2] * A3[2][0] + A3[0][2] * A3[2][1] * A3[1][0]

    require(perm3_val == identity + two_cycle_covers + hc_k3,
            "perm3_cycle_cover: permanent = identity + 2-cycle covers + HC poly")
    checked += 1

    # det3M: signed sum.  Identity is even (+), 2-cycle covers are odd (-),
    # Hamiltonian 3-cycles are even (+).
    det3_val = determinant(A3)
    det3_decomp = identity - two_cycle_covers + hc_k3
    require(det3_val == det3_decomp,
            "det3_cycle_cover: determinant = identity - 2-cycle covers + HC poly")
    checked += 1

    # For zero-diagonal A, perm3M = det3M = hcPolyOn K3 (in any ring).
    A3z = [[0, 3, 5], [7, 0, 13], [17, 19, 0]]
    perm3z = permanent(A3z)
    det3z = determinant(A3z)
    hc_k3z = A3z[0][1] * A3z[1][2] * A3z[2][0] + A3z[0][2] * A3z[2][1] * A3z[1][0]
    require(perm3z == hc_k3z, "zero-diag 3x3: permanent = hcPolyOn K3")
    require(det3z == hc_k3z, "zero-diag 3x3: determinant = hcPolyOn K3")
    checked += 2

    # --- n=4: perm4_eq_hcPolyOn_K4_add and det4_eq_neg_hcPolyOn_K4_add ---
    # For zero-diagonal A:
    #   perm4 A = hcPolyOn K4 + doubleTwoCycles A
    #   det4 A  = -hcPolyOn K4 + doubleTwoCycles A
    A4 = [[0, 2, 3, 5], [7, 0, 11, 13], [17, 19, 0, 23], [29, 31, 37, 0]]

    perm4_val = permanent(A4)
    det4_val = determinant(A4)

    # hcPolyOn K4: the six directed Hamiltonian 4-cycles starting at 0.
    # Each cycle is a permutation of {1,2,3} appended to 0.
    hc_k4 = 0
    for perm in itertools.permutations([1, 2, 3]):
        cyc = [0] + list(perm)
        term = 1
        for e in cycle_edges(cyc):
            term *= A4[e[0]][e[1]]
        hc_k4 += term

    # doubleTwoCycles: the three covers by two disjoint 2-cycles:
    #   (0 1)(2 3): A01 * A10 * A23 * A32
    #   (0 2)(1 3): A02 * A20 * A13 * A31
    #   (0 3)(1 2): A03 * A30 * A12 * A21
    dtc = (A4[0][1] * A4[1][0] * A4[2][3] * A4[3][2] +
           A4[0][2] * A4[2][0] * A4[1][3] * A4[3][1] +
           A4[0][3] * A4[3][0] * A4[1][2] * A4[2][1])

    require(perm4_val == hc_k4 + dtc,
            "perm4_eq_hcPolyOn_K4_add: permanent = HC poly + double-two-cycles")
    checked += 1
    require(det4_val == -hc_k4 + dtc,
            "det4_eq_neg_hcPolyOn_K4_add: determinant = -HC poly + double-two-cycles")
    checked += 1

    # In characteristic 2, det4 = perm4 for every A (det4_eq_perm4_of_char2).
    # Verify by checking det4 % 2 == perm4 % 2 on a concrete matrix.
    A4b = [[1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]
    require(permanent(A4b) % 2 == determinant(A4b) % 2,
            "det4 = perm4 mod 2 on concrete matrix")
    checked += 1

    return checked


def verify_char2():
    checked = 0
    # Determinant equals permanent modulo 2 for several exact matrices.
    matrices = [
        [[1, 1, 1], [1, 1, 1], [1, 1, 1]],
        [[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]],
        [[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]],
        [[3, 5, 7, 11], [13, 17, 19, 23], [29, 31, 37, 41], [43, 47, 53, 59]],
    ]
    for mat in matrices:
        p = permanent(mat)
        d = determinant(mat)
        require(p % 2 == d % 2, "permanent equals determinant modulo 2")
        checked += 1
    # No element y of F_2 solves 2*y = 1.
    for y in (0, 1):
        require((2 * y) % 2 != 1, "F2 has no half")
    checked += 1
    # Homomorphism: reducing integer cycle weights mod 2 commutes with HC poly.
    verts = [0, 1, 2, 3]
    edges = {(0, 1), (1, 2), (2, 3), (3, 0), (0, 2), (2, 1), (1, 3), (3, 2)}
    cycles = [[0, 1, 2, 3], [0, 1, 3, 2], [0, 2, 1, 3], [0, 2, 3, 1]]
    weights_z = {}
    for idx, edge in enumerate(sorted(edges)):
        weights_z[edge] = poly_const(idx * idx + 3 * idx + 2)
    weights_f2 = {e: poly_mod(p, 2) for e, p in weights_z.items()}
    poly_z = hc_poly(verts, edges, weights_z, cycles, None)
    poly_f2 = hc_poly(verts, edges, weights_f2, cycles, 2)
    require(poly_mod(poly_z, 2) == poly_f2, "char-2 HC homomorphism")
    checked += 1
    # Weighted edge-restricted graph mod 2 matches integer reduction.
    weights_vars = {(0, 1): poly_var("a"), (1, 2): poly_var("b"),
                    (2, 3): poly_var("c"), (3, 0): poly_var("d")}
    for edge in edges:
        if edge not in weights_vars:
            weights_vars[edge] = poly_const(1)
    pz = hc_poly(verts, edges, weights_vars, cycles, None)
    pf = hc_poly(verts, edges, weights_vars, cycles, 2)
    require(poly_mod(pz, 2) == pf, "char-2 weighted cycle polynomial reduction")
    checked += 1
    return checked


def rat_floor(q):
    return q.numerator // q.denominator


def verify_bss():
    checked = 0
    # Exact constants from the Lean development.
    paper = Fraction(1, 1600) / 1600
    bss = paper / 3
    four_thirds = Fraction(4, 3)
    require(paper == Fraction(1, 1600 * 1600), "paper exponent constant exact")
    require(bss == Fraction(1, 3 * 1600 * 1600), "BSS exponent constant exact")
    require(paper > 0 and bss > 0, "exponent constants positive")
    require(bss < paper, "BSS constant strictly below paper constant")
    require(four_thirds > 1, "4/3 exceeds 1")
    checked += 5

    # frontier_preservation: c*n^(3Q) + d < (a/2)*n^(4Q) for all n >= N.
    instances = [
        (Fraction(1, 1), Fraction(3, 2), Fraction(7, 5), 1),
        (Fraction(5, 3), Fraction(11, 4), Fraction(2, 9), 2),
        (Fraction(1, 7), Fraction(100, 1), Fraction(100, 1), 1),
    ]
    for a, c, d, Q in instances:
        q = a / 4
        n1 = rat_floor(c / q) + 1
        n2 = rat_floor(d / q) + 1
        N = max(1, n1, n2)
        for n in range(N, N + 20):
            lhs = c * Fraction(n ** (3 * Q)) + d
            rhs = (a / 2) * Fraction(n ** (4 * Q))
            require(lhs < rhs, "frontier polynomial loss inequality")
            checked += 1
    # no_local_transport_above_four_thirds concrete witness.
    a = Fraction(1, 1)
    b = Fraction(1, 1)
    c = Fraction(1, 1)
    d = Fraction(1, 1)
    P = 2
    Q = 1
    require(4 * Q < 3 * P, "strict exponent gap above 4/3")
    q = a / 4
    N = max(1, rat_floor(c / q) + 1, rat_floor(d / q) + 1)
    M = rat_floor((a / 2) / b) + 1
    n = N + M + 1
    require(4 * Q < 3 * P, "witness uses 4Q < 3P")
    lhs = c * Fraction(n ** (3 * Q)) + d
    mid = (a / 2) * Fraction(n ** (4 * Q))
    rhs = b * Fraction(n ** (3 * P))
    require(lhs < mid and mid < rhs, "two-sided exponent separation witness")
    checked += 3

    # Sharp integer threshold for 4Q < 3P and its failure at equality.
    for Qv in range(1, 9):
        Pmin = (4 * Qv) // 3 + 1
        require(4 * Qv < 3 * Pmin, "minimal P above 4/3 gap")
        require(not (4 * Qv < 3 * (Pmin - 1)), "previous P fails strict gap")
        checked += 2
    require(not (4 * 3 < 3 * 4), "equality at 4/3 is not a strict gap")
    require(4 * 3 < 3 * 5, "next integer above 4/3 is strict")
    checked += 2
    return checked


def main():
    gate_checks = verify_gates()
    cnf_checks, cnf_instances = verify_cnf_projection()
    graph_checks = verify_graph_projection()
    cnf_dgraph_checks = verify_cnf_to_dgraph()
    cycle_cover_checks = verify_cycle_covers()
    char2_checks = verify_char2()
    bss_checks = verify_bss()
    print("VPVNP_BSS_EXACT_VERIFIER")
    print("gates_checks=%d" % gate_checks)
    print("cnf_instances=%d cnf_checks=%d" % (cnf_instances, cnf_checks))
    print("graph_checks=%d" % graph_checks)
    print("cnf_to_dgraph_checks=%d" % cnf_dgraph_checks)
    print("cycle_cover_checks=%d" % cycle_cover_checks)
    print("char2_checks=%d" % char2_checks)
    print("bss_checks=%d" % bss_checks)
    print("TOTAL_CHECKS=%d" % CHECKS)
    print("ALL_CHECKS_PASSED")


if __name__ == "__main__":
    main()
