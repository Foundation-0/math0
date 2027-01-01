"""Exact finite NOR + composition relation-algebra miner.

Relations on a vertex set of size n are Python ints. Bit i*n+j is the
pair (i, j). The only operations used to build algebras are entrywise NOR
and Boolean matrix multiplication (relational composition). No third-party
libraries. The file contains no assertion statements. stdout is deterministic.
"""

from __future__ import annotations


def mask_of(n):
    return (1 << (n * n)) - 1


def nor(n, rel_a, rel_b):
    return (~(rel_a | rel_b)) & mask_of(n)


def neg(n, rel):
    return nor(n, rel, rel)


def bor(n, rel_a, rel_b):
    both_absent = nor(n, rel_a, rel_b)
    return nor(n, both_absent, both_absent)


def band(n, rel_a, rel_b):
    return nor(n, neg(n, rel_a), neg(n, rel_b))


def compose(n, rel_a, rel_b):
    out = 0
    rowmask = (1 << n) - 1
    for src in range(n):
        row = (rel_a >> (src * n)) & rowmask
        if row == 0:
            continue
        acc = 0
        rest = row
        while rest:
            bit = rest & -rest
            mid = bit.bit_length() - 1
            acc |= (rel_b >> (mid * n)) & rowmask
            rest ^= bit
        out |= acc << (src * n)
    return out


def ident(n):
    eye = 0
    for vtx in range(n):
        eye |= 1 << (vtx * n + vtx)
    return eye


def transpose(n, rel):
    out = 0
    rest = rel
    while rest:
        bit = rest & -rest
        idx = bit.bit_length() - 1
        src, dst = divmod(idx, n)
        out |= 1 << (dst * n + src)
        rest ^= bit
    return out


def delta(n, vtx):
    return 1 << (vtx * n + vtx)


def edge_list(n, rel):
    pairs = []
    for src in range(n):
        for dst in range(n):
            if (rel >> (src * n + dst)) & 1:
                pairs.append((src, dst))
    return pairs


def fmt_edges(n, rel):
    pairs = edge_list(n, rel)
    if not pairs:
        return "{}"
    return "{" + ",".join("%d->%d" % (src, dst) for src, dst in pairs) + "}"


def twin_term(n, edge, other):
    """Uniform NOR+composition term.

    Theta(E, F) holds of (x, y) exactly when the out-row of x in E equals
    the in-column of y in F and the out-row of x in F equals the in-column
    of y in E. Substituting F = E transpose yields the twin relation.
    """
    not_edge = neg(n, edge)
    not_other = neg(n, other)
    out_left = compose(n, edge, not_other)
    out_right = compose(n, not_edge, other)
    in_left = compose(n, other, not_edge)
    in_right = compose(n, not_other, edge)
    diff = bor(n, bor(n, out_left, out_right), bor(n, in_left, in_right))
    return neg(n, diff)


def twin_mask(n, edge):
    outs = []
    ins = []
    for src in range(n):
        out_row = 0
        in_col = 0
        for dst in range(n):
            if (edge >> (src * n + dst)) & 1:
                out_row |= 1 << dst
            if (edge >> (dst * n + src)) & 1:
                in_col |= 1 << dst
        outs.append(out_row)
        ins.append(in_col)
    rel = 0
    for src in range(n):
        for dst in range(n):
            if outs[src] == outs[dst] and ins[src] == ins[dst]:
                rel |= 1 << (src * n + dst)
    return rel


def wl_color(n, generators):
    """Existential 2-dimensional color refinement.

    Initial colors are the Venn atoms of the generators. A round replaces
    the color of a pair by the set of witnessed (left color, right color)
    midpoint pairs. Stable classes are the atoms of the NOR+composition
    algebra: Boolean combinations never split classes, and a class splits
    exactly when some atom composition is non-constant on it.
    """
    n2 = n * n
    color = [0] * n2
    for gen_index, gen in enumerate(generators):
        rest = gen
        while rest:
            bit = rest & -rest
            color[bit.bit_length() - 1] |= 1 << gen_index
            rest ^= bit
    while True:
        kinds = max(color) + 1
        sigs = [None] * n2
        for src in range(n):
            base = src * n
            for dst in range(n):
                seen = 0
                for mid in range(n):
                    left = color[base + mid]
                    right = color[mid * n + dst]
                    seen |= 1 << (left * kinds + right)
                sigs[base + dst] = (color[base + dst], seen)
        order = sorted(range(n2), key=lambda idx: sigs[idx])
        fresh = [0] * n2
        nxt = 0
        prev = None
        for idx in order:
            sig = sigs[idx]
            if sig != prev:
                if prev is not None:
                    nxt += 1
                prev = sig
            fresh[idx] = nxt
        if nxt + 1 == kinds:
            rename = {}
            stable = True
            for idx in range(n2):
                old = color[idx]
                new = fresh[idx]
                seen = rename.get(old)
                if seen is None:
                    rename[old] = new
                elif seen != new:
                    stable = False
                    break
            if stable and len(rename) == kinds:
                return fresh
        color = fresh


def in_algebra(n, rel, color):
    seen = {}
    n2 = n * n
    for idx in range(n2):
        bit = (rel >> idx) & 1
        kind = color[idx]
        prev = seen.get(kind)
        if prev is None:
            seen[kind] = bit
        elif prev != bit:
            return False
    return True


def atom_count(color):
    if not color:
        return 0
    return max(color) + 1


def split_atoms(n, generators):
    """Independent closure, used only to audit the color refinement."""
    atoms = [mask_of(n)]

    def refine(current, rel):
        nxt = []
        changed = False
        for atom in current:
            inside = atom & rel
            outside = atom & ~rel
            if inside and outside:
                changed = True
                nxt.append(inside)
                nxt.append(outside)
            else:
                nxt.append(atom)
        return nxt, changed

    for gen in generators:
        atoms, _changed = refine(atoms, gen)
    guard = 0
    while True:
        guard += 1
        if guard > n * n + 3:
            return atoms, False
        changed = False
        products = []
        for left in atoms:
            for right in atoms:
                products.append(compose(n, left, right))
        for prod in products:
            atoms, grew = refine(atoms, prod)
            if grew:
                changed = True
        if not changed:
            return atoms, True


def out_in_sets(n, edge):
    outs = []
    ins = []
    for src in range(n):
        out_row = 0
        in_col = 0
        for dst in range(n):
            if (edge >> (src * n + dst)) & 1:
                out_row |= 1 << dst
            if (edge >> (dst * n + src)) & 1:
                in_col |= 1 << dst
        outs.append(out_row)
        ins.append(in_col)
    return outs, ins


def is_extensional(n, edge):
    _outs, ins = out_in_sets(n, edge)
    return len(set(ins)) == n


def is_coextensional(n, edge):
    outs, _ins = out_in_sets(n, edge)
    return len(set(outs)) == n


def is_acyclic(n, edge):
    indeg = [0] * n
    succ = [[] for _ in range(n)]
    for src in range(n):
        for dst in range(n):
            if (edge >> (src * n + dst)) & 1:
                succ[src].append(dst)
                indeg[dst] += 1
    queue = [vtx for vtx in range(n) if indeg[vtx] == 0]
    seen = 0
    while queue:
        vtx = queue.pop()
        seen += 1
        for dst in succ[vtx]:
            indeg[dst] -= 1
            if indeg[dst] == 0:
                queue.append(dst)
    return seen == n


def is_tournament(n, edge):
    for src in range(n):
        if (edge >> (src * n + src)) & 1:
            return False
        for dst in range(src + 1, n):
            forward = (edge >> (src * n + dst)) & 1
            back = (edge >> (dst * n + src)) & 1
            if forward + back != 1:
                return False
    return True


def is_permutation(n, edge):
    row = [0] * n
    col = [0] * n
    for src in range(n):
        for dst in range(n):
            if (edge >> (src * n + dst)) & 1:
                row[src] += 1
                col[dst] += 1
                if row[src] > 1 or col[dst] > 1:
                    return False
    return all(val == 1 for val in row) and all(val == 1 for val in col)


def conjugate(n, rel, perm):
    out = 0
    rest = rel
    while rest:
        bit = rest & -rest
        idx = bit.bit_length() - 1
        src, dst = divmod(idx, n)
        out |= 1 << (perm[src] * n + perm[dst])
        rest ^= bit
    return out


def aut_count(n, edge):
    """Brute-force |Aut| for n <= 8.

    Larger extensional acyclic digraphs return 1 by the Mostowski argument:
    an automorphism fixes every vertex by induction on foundation rank, because
    the in-neighborhood determines the vertex. Other large digraphs return -1
    (not enumerated).
    """
    if n > 8:
        if is_extensional(n, edge) and is_acyclic(n, edge):
            return 1
        return -1
    perm = list(range(n))
    total = [0]

    def rec(depth):
        if depth == n:
            if conjugate(n, edge, perm) == edge:
                total[0] += 1
            return
        for idx in range(depth, n):
            perm[depth], perm[idx] = perm[idx], perm[depth]
            rec(depth + 1)
            perm[depth], perm[idx] = perm[idx], perm[depth]

    rec(0)
    return total[0]


def vn_membership(rank):
    """Ackermann coding of the membership digraph on V_rank.

    Vertices are 0 .. |V_rank|-1. The bit i of j is set exactly when i in j.
    """
    size = 0
    for _ in range(rank):
        size = 1 << size
    edge = 0
    for container in range(size):
        members = container
        while members:
            bit = members & -members
            member = bit.bit_length() - 1
            edge |= 1 << (member * size + container)
            members ^= bit
    return size, edge


def analyze(n, edge):
    eye = ident(n)
    other = transpose(n, edge)
    color_e = wl_color(n, (edge,))
    color_b = wl_color(n, (edge, other))
    theta = twin_term(n, edge, other)
    twins = twin_mask(n, edge)
    return {
        "n": n,
        "E": edge,
        "ET": other,
        "atoms_E": atom_count(color_e),
        "atoms_B": atom_count(color_b),
        "I_in_E": in_algebra(n, eye, color_e),
        "I_in_B": in_algebra(n, eye, color_b),
        "ET_in_E": in_algebra(n, other, color_e),
        "theta_is_I": theta == eye,
        "theta_is_twins": theta == twins,
        "twin_free": twins == eye,
        "ext": is_extensional(n, edge),
        "coext": is_coextensional(n, edge),
        "acyclic": is_acyclic(n, edge),
        "tournament": is_tournament(n, edge),
        "perm": is_permutation(n, edge),
        "sym": edge == other,
        "aut": aut_count(n, edge),
    }


def replay_image(n, edge, image_other):
    """Replay NOR+composition closure with E fixed and E transpose sent to image_other.

    Returns 'id', 'nonid', or 'fail'.
    """
    other = transpose(n, edge)
    full = mask_of(n)
    images = {}
    order = []

    def add(rel, image):
        prev = images.get(rel)
        if prev is None:
            images[rel] = image
            order.append(rel)
            return True
        return prev == image

    if not add(edge, edge):
        return "fail"
    if not add(other, image_other):
        return "fail"
    cursor = 0
    limit = full + 1
    while cursor < len(order):
        left = order[cursor]
        left_image = images[left]
        partner = 0
        while partner < len(order):
            right = order[partner]
            right_image = images[right]
            pairs = ((left, left_image, right, right_image),)
            if left != right:
                pairs = (
                    (left, left_image, right, right_image),
                    (right, right_image, left, left_image),
                )
            for rel_x, im_x, rel_y, im_y in pairs:
                res_nor = nor(n, rel_x, rel_y)
                im_nor = nor(n, im_x, im_y)
                if not add(res_nor, im_nor):
                    return "fail"
                res_cmp = compose(n, rel_x, rel_y)
                im_cmp = compose(n, im_x, im_y)
                if not add(res_cmp, im_cmp):
                    return "fail"
            if len(order) > limit:
                return "overflow"
            partner += 1
        cursor += 1
    for rel, image in images.items():
        if rel != image:
            return "nonid"
    return "id"


def homo_census(n):
    total = 1 << (n * n)
    definable = 0
    searched = 0
    nonid = 0
    bad_id = 0
    id_checked = 0
    checked_images = 0
    witness = None
    for edge in range(total):
        other = transpose(n, edge)
        color_e = wl_color(n, (edge,))
        color_b = wl_color(n, (edge, other))
        # Full closure replay is quadratic in the number of relations (2^atoms).
        # Check the identity image on every coarse algebra, where that number is small.
        if atom_count(color_b) <= 6:
            id_checked += 1
            if replay_image(n, edge, other) != "id":
                bad_id += 1
        if in_algebra(n, other, color_e):
            definable += 1
            continue
        searched += 1
        out_deg = []
        in_deg = []
        for src in range(n):
            outs = 0
            ins = 0
            for dst in range(n):
                if (other >> (src * n + dst)) & 1:
                    outs += 1
                if (other >> (dst * n + src)) & 1:
                    ins += 1
            out_deg.append(outs)
            in_deg.append(ins)
        out_key = tuple(sorted(out_deg))
        in_key = tuple(sorted(in_deg))
        pop = 0
        rest = other
        while rest:
            pop += 1
            rest ^= rest & -rest
        found = False
        for image in range(total):
            if image == other:
                continue
            image_pop = 0
            rest = image
            while rest:
                image_pop += 1
                rest ^= rest & -rest
            if image_pop != pop:
                continue
            outs = []
            ins = []
            degree_ok = True
            for src in range(n):
                out_n = 0
                in_n = 0
                for dst in range(n):
                    if (image >> (src * n + dst)) & 1:
                        out_n += 1
                    if (image >> (dst * n + src)) & 1:
                        in_n += 1
                outs.append(out_n)
                ins.append(in_n)
            if tuple(sorted(outs)) != out_key or tuple(sorted(ins)) != in_key:
                degree_ok = False
            if not degree_ok:
                continue
            checked_images += 1
            status = replay_image(n, edge, image)
            if status == "nonid":
                found = True
                if witness is None:
                    witness = (edge, image, other)
                break
            if status == "overflow":
                return {
                    "overflow": 1,
                    "edge": edge,
                    "image": image,
                }
        if found:
            nonid += 1
    return {
        "n": n,
        "total": total,
        "definable": definable,
        "searched": searched,
        "nonid": nonid,
        "bad_id": bad_id,
        "checked_images": checked_images,
        "id_checked": id_checked,
        "witness": witness,
        "overflow": 0,
    }


def atom_autos(n, max_factor):
    """Multiplication-table automorphisms of <E, E transpose> that preserve E."""
    total = 1 << (n * n)
    n2 = n * n
    checked = 0
    skipped = 0
    nontrivial = 0
    witness = None

    def permutations(items):
        items = list(items)
        if not items:
            yield ()
            return
        for idx in range(len(items)):
            rest = items[:idx] + items[idx + 1 :]
            for tail in permutations(rest):
                yield (items[idx],) + tail

    for edge in range(total):
        other = transpose(n, edge)
        color = wl_color(n, (edge, other))
        kinds = max(color) + 1
        masks = [0] * kinds
        inside = [False] * kinds
        for idx in range(n2):
            masks[color[idx]] |= 1 << idx
            if (edge >> idx) & 1:
                inside[color[idx]] = True
        left = [idx for idx in range(kinds) if inside[idx]]
        right = [idx for idx in range(kinds) if not inside[idx]]
        factor = 1
        for val in range(2, len(left) + 1):
            factor *= val
        for val in range(2, len(right) + 1):
            factor *= val
        if factor <= 1:
            continue
        if factor > max_factor:
            skipped += 1
            continue
        table = [[0] * kinds for _ in range(kinds)]
        closed = True
        for i in range(kinds):
            for j in range(kinds):
                prod = compose(n, masks[i], masks[j])
                acc = 0
                for t in range(kinds):
                    inter = prod & masks[t]
                    if inter:
                        if inter != masks[t]:
                            closed = False
                        acc |= 1 << t
                table[i][j] = acc
        if not closed:
            return {"closed_fail": edge, "checked": checked}
        checked += 1
        found = None
        for perm_left in permutations(left):
            for perm_right in permutations(right):
                sigma = [0] * kinds
                for src, dst in zip(left, perm_left):
                    sigma[src] = dst
                for src, dst in zip(right, perm_right):
                    sigma[src] = dst
                if all(sigma[idx] == idx for idx in range(kinds)):
                    continue
                ok = True
                for i in range(kinds):
                    for j in range(kinds):
                        acc = table[i][j]
                        image = 0
                        while acc:
                            bit = acc & -acc
                            image |= 1 << sigma[bit.bit_length() - 1]
                            acc ^= bit
                        if image != table[sigma[i]][sigma[j]]:
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    found = sigma
                    break
            if found is not None:
                break
        if found is not None:
            nontrivial += 1
            if witness is None:
                witness = (edge, found)
    return {
        "n": n,
        "checked": checked,
        "skipped": skipped,
        "nontrivial": nontrivial,
        "witness": witness,
        "closed_fail": None,
    }


def census(n):
    eye = ident(n)
    total = 1 << (n * n)
    counts = {
        "n": n,
        "total": total,
        "twin_free": 0,
        "I_in_E": 0,
        "I_in_B": 0,
        "ET_in_E": 0,
        "I_without_ET": 0,
        "twins_and_I": 0,
        "twin_free_no_I": 0,
        "theta_mismatch": 0,
        "iff_mismatch": 0,
        "twin_free_ne_ext_coext": 0,
        "ext_wf_aut": 0,
        "aut_gt1": 0,
        "aut_gt1_twin_free": 0,
        "sym": 0,
        "sym_tf": 0,
        "sym_tf_I_in_E": 0,
        "tourn": 0,
        "tourn_I_E": 0,
        "tourn_ET_E": 0,
        "tourn_not_tf": 0,
        "perm": 0,
        "perm_I_fail": 0,
        "perm_ET_fail": 0,
    }
    minima = {
        "no_ET": None,
        "I_without_ET": None,
        "rigid_not_ext": None,
        "ext_not_wf_aut_gt1": None,
        "aut_gt1": None,
    }
    for edge in range(total):
        other = transpose(n, edge)
        color_e = wl_color(n, (edge,))
        color_b = wl_color(n, (edge, other))
        eye_in_e = in_algebra(n, eye, color_e)
        eye_in_b = in_algebra(n, eye, color_b)
        other_in_e = in_algebra(n, other, color_e)
        theta = twin_term(n, edge, other)
        twins = twin_mask(n, edge)
        twin_free = twins == eye
        if theta != twins:
            counts["theta_mismatch"] += 1
        if eye_in_b != twin_free:
            counts["iff_mismatch"] += 1
        if twin_free:
            counts["twin_free"] += 1
        if eye_in_e:
            counts["I_in_E"] += 1
        if eye_in_b:
            counts["I_in_B"] += 1
        if other_in_e:
            counts["ET_in_E"] += 1
        if eye_in_e and not other_in_e:
            counts["I_without_ET"] += 1
            if minima["I_without_ET"] is None:
                minima["I_without_ET"] = edge
        if (not twin_free) and eye_in_b:
            counts["twins_and_I"] += 1
        if twin_free and not eye_in_b:
            counts["twin_free_no_I"] += 1
        if not other_in_e and minima["no_ET"] is None:
            minima["no_ET"] = edge
        ext = is_extensional(n, edge)
        coext = is_coextensional(n, edge)
        if twin_free != (ext and coext):
            counts["twin_free_ne_ext_coext"] += 1
        acyclic = is_acyclic(n, edge)
        aut = aut_count(n, edge)
        if ext and acyclic and aut != 1:
            counts["ext_wf_aut"] += 1
        if aut > 1:
            counts["aut_gt1"] += 1
            if minima["aut_gt1"] is None:
                minima["aut_gt1"] = edge
            if twin_free:
                counts["aut_gt1_twin_free"] += 1
        if (not ext) and aut == 1 and minima["rigid_not_ext"] is None:
            minima["rigid_not_ext"] = edge
        if ext and (not acyclic) and aut > 1 and minima["ext_not_wf_aut_gt1"] is None:
            minima["ext_not_wf_aut_gt1"] = edge
        if edge == other:
            counts["sym"] += 1
            if twin_free:
                counts["sym_tf"] += 1
                if eye_in_e:
                    counts["sym_tf_I_in_E"] += 1
        if is_tournament(n, edge):
            counts["tourn"] += 1
            if eye_in_e:
                counts["tourn_I_E"] += 1
            if other_in_e:
                counts["tourn_ET_E"] += 1
            if not twin_free:
                counts["tourn_not_tf"] += 1
        if is_permutation(n, edge):
            counts["perm"] += 1
            if not eye_in_e:
                counts["perm_I_fail"] += 1
            if not other_in_e:
                counts["perm_ET_fail"] += 1
    return counts, minima


def iter_tournaments(n):
    pairs = [(src, dst) for src in range(n) for dst in range(src + 1, n)]
    width = len(pairs)
    for mask in range(1 << width):
        edge = 0
        for bit, (src, dst) in enumerate(pairs):
            if (mask >> bit) & 1:
                edge |= 1 << (src * n + dst)
            else:
                edge |= 1 << (dst * n + src)
        yield edge


def iter_strict_posets(n):
    pairs = [(src, dst) for src in range(n) for dst in range(src + 1, n)]
    width = len(pairs)
    limit = 1
    for _ in range(width):
        limit *= 3
    for mask in range(limit):
        edge = 0
        cursor = mask
        for src, dst in pairs:
            digit = cursor % 3
            cursor //= 3
            if digit == 1:
                edge |= 1 << (src * n + dst)
            elif digit == 2:
                edge |= 1 << (dst * n + src)
        if compose(n, edge, edge) & ~edge:
            continue
        yield edge


def iter_cayley(n):
    for mask in range(1 << n):
        edge = 0
        for src in range(n):
            step = mask
            while step:
                bit = step & -step
                add = bit.bit_length() - 1
                dst = (src + add) % n
                edge |= 1 << (src * n + dst)
                step ^= bit
        yield mask, edge


def iter_permutations(n):
    perm = list(range(n))

    def rec(depth):
        if depth == n:
            edge = 0
            for src in range(n):
                edge |= 1 << (src * n + perm[src])
            yield edge
            return
        for idx in range(depth, n):
            perm[depth], perm[idx] = perm[idx], perm[depth]
            yield from rec(depth + 1)
            perm[depth], perm[idx] = perm[idx], perm[depth]

    yield from rec(0)


def family_summary(name, n, edges):
    eye = ident(n)
    total = 0
    twin_free = 0
    eye_e = 0
    eye_b = 0
    other_e = 0
    aut_gt = 0
    ext_wf = 0
    ext_wf_bad = 0
    both_dir_I = 0
    compute_aut = n <= 7
    for edge in edges:
        total += 1
        other = transpose(n, edge)
        color_e = wl_color(n, (edge,))
        color_b = wl_color(n, (edge, other))
        tf = twin_mask(n, edge) == eye
        i_e = in_algebra(n, eye, color_e)
        i_b = in_algebra(n, eye, color_b)
        t_e = in_algebra(n, other, color_e)
        if tf:
            twin_free += 1
        if i_e:
            eye_e += 1
        if i_b:
            eye_b += 1
        if t_e:
            other_e += 1
        if i_e and t_e:
            both_dir_I += 1
        ext = is_extensional(n, edge)
        acyclic = is_acyclic(n, edge)
        aut = aut_count(n, edge) if compute_aut else -1
        if ext and acyclic:
            ext_wf += 1
            if compute_aut and aut != 1:
                ext_wf_bad += 1
        if compute_aut and aut > 1:
            aut_gt += 1
    return {
        "name": name,
        "n": n,
        "total": total,
        "twin_free": twin_free,
        "I_in_E": eye_e,
        "I_in_B": eye_b,
        "ET_in_E": other_e,
        "aut_gt1": aut_gt if compute_aut else -1,
        "ext_wf": ext_wf,
        "ext_wf_bad": ext_wf_bad,
        "both": both_dir_I,
    }


def line_summary(row):
    return (
        "family name=%s n=%d total=%d twin_free=%d I_in_E=%d I_in_ET=%d ET_in_E=%d aut_gt1=%d ext_wf=%d ext_wf_aut_bad=%d"
        % (
            row["name"],
            row["n"],
            row["total"],
            row["twin_free"],
            row["I_in_E"],
            row["I_in_B"],
            row["ET_in_E"],
            row["aut_gt1"],
            row["ext_wf"],
            row["ext_wf_bad"],
        )
    )


def named_line(name, n, edge):
    if n == 0:
        return "named %s n=0 empty-universe" % name
    info = analyze(n, edge)
    return (
        "named %s n=%d edges=%s atoms_E=%d atoms_ET=%d I_in_E=%d I_in_ET=%d ET_in_E=%d twin_free=%d ext=%d wf=%d aut=%d perm=%d sym=%d tourn=%d"
        % (
            name,
            n,
            fmt_edges(n, edge),
            info["atoms_E"],
            info["atoms_B"],
            int(info["I_in_E"]),
            int(info["I_in_B"]),
            int(info["ET_in_E"]),
            int(info["twin_free"]),
            int(info["ext"]),
            int(info["acyclic"]),
            info["aut"],
            int(info["perm"]),
            int(info["sym"]),
            int(info["tournament"]),
        )
    )


def cycle_edge(n):
    edge = 0
    for src in range(n):
        dst = (src + 1) % n
        edge |= 1 << (src * n + dst)
    return edge


def path_edge(n):
    edge = 0
    for src in range(n - 1):
        edge |= 1 << (src * n + (src + 1))
    return edge


def linear_order(n):
    edge = 0
    for src in range(n):
        for dst in range(src + 1, n):
            edge |= 1 << (src * n + dst)
    return edge


def complete_loops(n):
    return mask_of(n)


def undirected_cycle(n):
    edge = 0
    for src in range(n):
        dst = (src + 1) % n
        edge |= 1 << (src * n + dst)
        edge |= 1 << (dst * n + src)
    return edge


def check_splitter(n, failures):
    mismatches = 0
    total = 1 << (n * n)
    for edge in range(total):
        other = transpose(n, edge)
        for gens in ((edge,), (edge, other)):
            atoms, stable = split_atoms(n, gens)
            if not stable:
                failures.append("splitter-unstable n=%d E=%d" % (n, edge))
                return
            color = wl_color(n, gens)
            masks = [0] * atom_count(color)
            for idx in range(n * n):
                masks[color[idx]] |= 1 << idx
            if tuple(sorted(atoms)) != tuple(sorted(masks)):
                mismatches += 1
                if mismatches <= 3:
                    failures.append(
                        "wl-split-mismatch n=%d E=%s gens=%d"
                        % (n, fmt_edges(n, edge), len(gens))
                    )
    if mismatches == 0:
        print("check wl_equals_split n=%d graphs=%d PASS" % (n, total))
    else:
        print("check wl_equals_split n=%d FAIL mismatches=%d" % (n, mismatches))


def iso_classes_I_without_ET(n):
    eye = ident(n)
    total = 1 << (n * n)
    groups = {}
    for edge in range(total):
        other = transpose(n, edge)
        color = wl_color(n, (edge,))
        if not in_algebra(n, eye, color):
            continue
        if in_algebra(n, other, color):
            continue
        best = None
        perm = list(range(n))

        def rec(depth, best_box):
            if depth == n:
                image = conjugate(n, edge, perm)
                if best_box[0] is None or image < best_box[0]:
                    best_box[0] = image
                return
            for idx in range(depth, n):
                perm[depth], perm[idx] = perm[idx], perm[depth]
                rec(depth + 1, best_box)
                perm[depth], perm[idx] = perm[idx], perm[depth]

        box = [None]
        rec(0, box)
        groups[box[0]] = groups.get(box[0], 0) + 1
    return groups


def main():
    failures = []
    print("RELALG_NOR_RIGIDITY")
    print("representation=bitmask")
    print("operations=entrywise_NOR,boolean_composition")
    print("audit=wl_vs_atom_splitting orders=1,2,3")

    for order in (1, 2, 3):
        check_splitter(order, failures)

    print("CENSUS_ALL_DIGRAPHS")
    minima_by_n = {}
    for order in (1, 2, 3, 4):
        counts, minima = census(order)
        minima_by_n[order] = minima
        print(
            "census n=%d total=%d twin_free=%d I_in_E=%d I_in_ET=%d ET_in_E=%d I_without_ET=%d twins_and_I=%d twin_free_no_I=%d theta_mismatch=%d iff_mismatch=%d twin_ne_ext=%d ext_wf_aut_bad=%d aut_gt1=%d aut_gt1_twin_free=%d sym=%d sym_tf=%d sym_tf_I=%d tourn=%d tourn_I_E=%d tourn_ET_E=%d tourn_not_tf=%d perm=%d perm_I_fail=%d perm_ET_fail=%d"
            % (
                counts["n"],
                counts["total"],
                counts["twin_free"],
                counts["I_in_E"],
                counts["I_in_B"],
                counts["ET_in_E"],
                counts["I_without_ET"],
                counts["twins_and_I"],
                counts["twin_free_no_I"],
                counts["theta_mismatch"],
                counts["iff_mismatch"],
                counts["twin_free_ne_ext_coext"],
                counts["ext_wf_aut"],
                counts["aut_gt1"],
                counts["aut_gt1_twin_free"],
                counts["sym"],
                counts["sym_tf"],
                counts["sym_tf_I_in_E"],
                counts["tourn"],
                counts["tourn_I_E"],
                counts["tourn_ET_E"],
                counts["tourn_not_tf"],
                counts["perm"],
                counts["perm_I_fail"],
                counts["perm_ET_fail"],
            )
        )
        for key in ("no_ET", "I_without_ET", "rigid_not_ext", "ext_not_wf_aut_gt1", "aut_gt1"):
            edge = minima[key]
            if edge is None:
                print("witness n=%d kind=%s NONE" % (order, key))
            else:
                print("witness n=%d kind=%s edges=%s" % (order, key, fmt_edges(order, edge)))

    print("ISO_I_WITHOUT_ET n=4")
    groups = iso_classes_I_without_ET(4)
    print("iso_classes=%d labeled=%d" % (len(groups), sum(groups.values())))
    for edge in sorted(groups):
        print("iso count=%d edges=%s" % (groups[edge], fmt_edges(4, edge)))

    print("HOMO_COARSE")
    for order in (1, 2, 3):
        row = homo_census(order)
        if row.get("overflow"):
            failures.append("homo-overflow n=%d" % order)
        print(
            "homo n=%d total=%d definable_ET=%d searched=%d nonid=%d bad_identity_replay=%d identity_replays=%d images_checked=%d overflow=%d"
            % (
                row["n"],
                row["total"],
                row["definable"],
                row["searched"],
                row["nonid"],
                row["bad_id"],
                row["id_checked"],
                row["checked_images"],
                row["overflow"],
            )
        )
        if row["witness"] is not None:
            edge, image, other = row["witness"]
            print(
                "homo_witness n=%d E=%s F=%s ET=%s"
                % (order, fmt_edges(order, edge), fmt_edges(order, image), fmt_edges(order, other))
            )
        if row["nonid"] != 0 or row["bad_id"] != 0 or row["overflow"] != 0:
            failures.append("homo-unexpected n=%d" % order)

    print("ATOM_TABLE_AUT")
    for order, bound in ((3, 100000), (4, 720)):
        row = atom_autos(order, bound)
        if row.get("closed_fail") is not None:
            failures.append("atom-not-closed n=%d E=%d" % (order, row["closed_fail"]))
        witness = row["witness"]
        witness_txt = "NONE"
        if witness is not None:
            witness_txt = fmt_edges(order, witness[0])
        print(
            "atom_aut n=%d max_factor=%d checked=%d skipped=%d nontrivial=%d witness=%s"
            % (order, bound, row["checked"], row["skipped"], row["nontrivial"], witness_txt)
        )

    print("PERMUTATION_POWERS")
    for order in (1, 2, 3, 4, 5, 6):
        total = 0
        i_fail = 0
        t_fail = 0
        eye = ident(order)
        for edge in iter_permutations(order):
            total += 1
            other = transpose(order, edge)
            color = wl_color(order, (edge,))
            if not in_algebra(order, eye, color):
                i_fail += 1
            if not in_algebra(order, other, color):
                t_fail += 1
        print("perm_family n=%d total=%d I_fail=%d ET_fail=%d" % (order, total, i_fail, t_fail))
        if i_fail or t_fail:
            failures.append("perm-family n=%d" % order)

    print("TOURNAMENTS")
    for order in (1, 2, 3, 4, 5, 6):
        row = family_summary("tournament", order, iter_tournaments(order))
        print(line_summary(row))
        if row["twin_free"] != row["total"] or row["I_in_B"] != row["total"]:
            failures.append("tournament-identity n=%d" % order)
        if row["I_in_E"] != row["ET_in_E"]:
            failures.append("tournament-transpose-iff n=%d" % order)

    print("STRICT_POSETS")
    for order in (1, 2, 3, 4, 5):
        row = family_summary("strict_poset", order, iter_strict_posets(order))
        print(line_summary(row))
        if row["ext_wf_bad"] != 0:
            failures.append("poset-ext-wf n=%d" % order)
        if row["I_in_B"] != row["twin_free"]:
            failures.append("poset-twin-iff n=%d" % order)

    print("CAYLEY_ZN")
    for order in (1, 2, 3, 4, 5, 6, 7, 8):
        row = family_summary("cayley_Zn", order, (edge for _mask, edge in iter_cayley(order)))
        print(line_summary(row))
        if row["I_in_B"] != row["twin_free"]:
            failures.append("cayley-twin-iff n=%d" % order)

    print("HEREDITARILY_FINITE")
    for rank in (0, 1, 2, 3, 4):
        size, edge = vn_membership(rank)
        print(named_line("V_%d" % rank, size, edge))
        if size > 0:
            info = analyze(size, edge)
            if not (info["ext"] and info["acyclic"] and info["aut"] == 1 and info["twin_free"] and info["I_in_B"]):
                failures.append("HF-expected-rigid rank=%d" % rank)

    print("NAMED_DIGRAPHS")
    named = []
    for order in (1, 2, 3, 4, 5, 6, 8):
        named.append(("empty_%d" % order, order, 0))
        named.append(("full_%d" % order, order, complete_loops(order)))
        named.append(("loop_only_0_n%d" % order, order, delta(order, 0)))
        if order >= 2:
            named.append(("arc_%d" % order, order, 1 << 1))
            named.append(("path_%d" % order, order, path_edge(order)))
            named.append(("cycle_%d" % order, order, cycle_edge(order)))
            named.append(("undirected_cycle_%d" % order, order, undirected_cycle(order)))
            named.append(("linear_order_%d" % order, order, linear_order(order)))
    for order in (3, 5, 7, 12):
        edge = 0
        for src in range(order):
            edge |= 1 << (src * order + ((src + 1) % order))
        named.append(("cayley_step1_%d" % order, order, edge))
    named.append(("n2_loop_plus_arc", 2, (1 << 0) | (1 << 1)))
    named.append((
        "n4_I_without_ET",
        4,
        (1 << 3)
        | (1 << (1 * 4 + 2))
        | (1 << (1 * 4 + 3))
        | (1 << (2 * 4 + 0))
        | (1 << (2 * 4 + 1))
        | (1 << (3 * 4 + 0)),
    ))
    seen = set()
    for name, order, edge in named:
        key = (name, order, edge)
        if key in seen:
            continue
        seen.add(key)
        print(named_line(name, order, edge))

    print("FAILURES %d" % len(failures))
    for item in failures:
        print("FAIL %s" % item)
    if failures:
        raise SystemExit(1)
    print("ALL_CHECKS_PASS")


if __name__ == "__main__":
    main()
