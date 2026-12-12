"""Checked unknotting paths encoded by crossing labels in Gauss words."""

from .diagram import inspect, require

# Each starting word below is *after* a single increasing type II move.
# Its two highest labels must cancel to a locked diagram. A tuple in the
# subsequent reduction names one face by its set of crossing labels.
_PROOFS = {
    "Hard9a": (
        (-1, 6, -2, 1, -10, -11, -3, -9, 4, -8, 11, 10, 5, 7, -6, 2, -7, 3, 8, -4, 9, -5),
        (-1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1),
        ((1, 5, 10), (1, 5, 11), (2, 7, 10), (1, 5, 11), (3, 8, 11), (2, 7, 10), (1, 5, 10),
         (3, 4, 11), (3, 9), (11,), (1, 5, 10), (1, 4), (2, 7, 10), (2, 8), (5, 7), (6,),
         (10,),)),
    "Hard9b": (
        (-1, 6, -2, 1, 10, 11, -3, 7, 4, -8, 5, -9, -11, -10, -6, 2, -7, -5, 8, -4, 9, 3),
        (-1, -1, -1, 1, 1, -1, -1, 1, 1, -1, 1),
        ((1, 6, 10), (1, 2, 10), (1,), (3, 6, 11), (6, 9), (5, 7, 11), (2, 5, 10), (5,),
         (2, 3, 10), (3,), (4, 8, 11), (11,), (4, 7), (2, 8), (10,),)),
    "Hard9c": (
        (-1, 6, -2, 7, -3, 1, 10, 11, 4, -9, -11, -10, 5, -8, -6, 2, -7, 3, 8, -4, 9, -5),
        (-1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1),
        ((1, 5, 10), (1, 9, 11), (1, 4), (11,), (3, 8, 10), (3, 9), (5, 8, 10), (10,), (5, 7),
         (2, 8), (6,),)),
    "Hard10a": (
        (-1, 5, -2, 1, -3, 9, -4, -7, -5, 2, -6, 11, 12, 3, 7, 10, -8, 4, -9, 8, -10, 6, -11, -12),
        (-1, -1, 1, 1, -1, 1, -1, -1, 1, -1, 1, -1),
        ((1, 3, 12), (1, 3, 11), (5, 7, 12), (1, 3, 11), (2, 3, 7), (3, 12), (6, 7, 10),
         (10, 11), (7,), (6, 8), (1, 9), (2, 4), (5,),)),
    "Hard10b": (
        (1, -5, 2, 11, 12, -1, 3, -9, 4, 7, 5, -2, 6, -10, -7, -3, 8, -4, 9, -8, 10, -6, -11, -12),
        (1, 1, 1, -1, 1, -1, -1, 1, -1, -1, -1, 1),
        ((2, 6, 11), (2, 10, 11), (2, 5, 7), (1, 2, 3), (2, 3, 12), (2, 6, 7), (2, 10), (7,),
         (3, 6, 11), (6, 8), (11, 12), (1, 9), (3, 4), (5,),)),
    "Hard10c": (
        (1, -5, 2, -11, -12, -1, -3, -8, 4, -10, 5, -2, 11, 12, 6, -9, 7, -4, 8, -7, 9, 3, 10, -6),
        (1, 1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1),
        ((1, 6, 12), (1, 6, 11), (3, 9, 12), (1, 6, 11), (3, 7, 12), (3, 8), (1, 6, 11),
         (4, 7, 12), (7,), (1, 6, 11), (9, 10, 12), (1, 4, 9), (1, 10), (9,), (4, 6, 12),
         (6,), (4, 5), (2, 12), (11,),)),
    "Hard10d": (
        (-1, 6, -2, 1, -3, 9, -4, 8, -5, 2, -6, -10, -7, 4, -8, 7, -9, 11, 12, 3, 10, 5, -11, -12),
        (-1, 1, 1, -1, -1, 1, -1, -1, 1, 1, 1, -1),
        ((1, 3, 12), (1, 9, 11), (6, 10, 12), (1, 9, 11), (1, 3, 11), (2, 5, 12), (5, 10),
         (1, 3, 11), (3, 12), (11,), (1, 9), (6, 7), (2, 8), (4,),)),
    "Hard10e": (
        (-1, 6, -2, 1, -11, -12, -3, 9, -4, 8, 12, 11, 5, -10, -6, 2, -7, 3, -8, 4, -9, -5, 10, 7),
        (-1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1, -1),
        ((3, 8, 12), (3, 4, 12), (3, 9, 12), (12,), (3, 5, 11), (5, 9, 11), (4, 8, 11), (11,),
         (5, 8), (4, 7, 10), (2, 4, 6), (4,), (1, 2, 6), (1,), (3, 7, 9), (7,), (3, 10),
         (2, 9), (6,),)),
    "Hard10f": (
        (-1, 7, -2, 1, -11, -12, -3, -10, 4, -9, 5, 8, 12, 11, -6, 2, -7, 3, -8, -4, 9, -5, 10, 6),
        (-1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1),
        ((3, 8, 12), (3, 8, 11), (5, 10, 12), (3, 8, 11), (9, 10, 12), (3, 4, 12), (3, 10),
         (12,), (4, 8, 11), (1, 4, 7), (1, 2, 4), (1,), (5, 9, 11), (11,), (5, 8), (6, 9),
         (4,), (2,), (7,),)),
    "Hard10g": (
        (1, -7, 2, -11, -12, -1, 3, -10, -4, 9, -5, 8, 6, 12, 11, -2, 7, -3, -8, 4, -9, 5, 10, -6),
        (1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1),
        ((1, 6, 12), (1, 6, 11), (3, 8, 12), (1, 6, 11), (5, 10, 12), (1, 6, 11), (3, 8, 11),
         (4, 9, 12), (12,), (4, 10), (3, 8, 11), (3, 9), (1, 6, 11), (1, 5), (6, 8), (7,),
         (2,), (11,),)),
    "Hard10h": (
        (-1, 7, -2, 1, -3, 8, -4, -9, 5, -10, 6, 2, -7, 3, -11, -12, -8, -6, 9, -5, 10, 4, 12, 11),
        (-1, 1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1),
        ((4, 8, 12), (3, 4, 11), (6, 10, 12), (3, 4, 11), (4, 8, 11), (5, 6, 12), (4, 8, 11),
         (3, 4, 11), (6, 9, 12), (12,), (6, 8), (3, 9), (4, 5, 11), (4, 10), (11,), (1, 5),
         (2,), (7,),)),
    "Hard10i": (
        (-1, 7, -2, 1, -11, -12, -3, 8, 12, 11, 4, -9, 5, -10, -6, 2, -7, 3, -8, 6, 9, -5, 10, -4),
        (-1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1),
        ((1, 4, 11), (3, 8, 12), (12,), (4, 7, 8), (2, 8, 11), (4, 11), (3, 6, 8), (3, 9),
         (1, 8, 10), (1, 5), (8,), (6, 10), (2,), (7,),)),
    "Hard10j": (
        (-1, 7, -2, 1, -11, -12, -3, -10, 4, -9, 12, 11, 5, 8, -6, 2, -7, 6, -8, 3, 9, -4, 10, -5),
        (-1, 1, -1, 1, 1, -1, 1, -1, 1, 1, -1, 1),
        ((1, 5, 11), (3, 9, 12), (1, 5, 11), (3, 4, 12), (3, 10), (12,), (1, 5, 11), (1, 4),
         (5, 9, 11), (11,), (5, 8), (6, 9), (2,), (7,),)),
    "Hard10k": (
        (-1, 6, -2, 1, -3, 9, -4, 8, -5, -10, -6, 2, -7, 4, -8, 5, -9, 11, 12, 3, 10, 7, -11, -12),
        (-1, -1, 1, 1, 1, -1, 1, 1, 1, -1, 1, -1),
        ((1, 3, 12), (1, 9, 11), (6, 10, 12), (1, 9, 11), (1, 3, 11), (2, 7, 12), (7, 10),
         (1, 3, 11), (3, 12), (11,), (1, 9), (2, 4), (5, 6), (8,),)),
    "Hard10l": (
        (-1, 6, -2, 1, 11, 12, -3, 9, -4, 8, -5, -10, -12, -11, -6, 2, -7, 4, -8, 5, -9, 7, 10, 3),
        (-1, -1, -1, 1, 1, -1, -1, 1, 1, 1, -1, 1),
        ((1, 6, 11), (1, 2, 11), (1,), (3, 6, 12), (6, 10), (3, 7, 11), (2, 3, 7), (3,),
         (5, 9, 12), (5, 7), (2, 9, 11), (9,), (11, 12), (2, 4), (8,),)),
    "Hard10m": (
        (1, -7, 2, 11, 12, -1, 3, -10, -4, 9, -5, 8, 6, -2, 7, 4, -8, 5, -9, -6, -11, -12, 10, -3),
        (1, -1, 1, -1, -1, 1, -1, -1, -1, 1, -1, 1),
        ((2, 6, 11), (6, 7, 11), (1, 11, 12), (3, 11, 12), (4, 6, 9), (3, 11, 12),
         (1, 11, 12), (4, 5, 6), (1, 11, 12), (3, 11, 12), (4, 6, 8), (6,), (2, 4, 7), (4,),
         (1, 2, 7), (1,), (2, 7, 8), (8,), (2, 3, 7), (3,), (2, 5, 7), (5,), (2, 9, 11),
         (2, 10), (9, 12), (7,), (11,),)),
}


def _diagram(word, signs):
    """Form the PD. A positive visit goes over, a negative one goes under."""
    visits = {x: i for i, x in enumerate(word)}
    require(len(visits) == len(word) and all(-x in visits for x in word), "unpaired visit")
    rows = []
    for x in sorted(v for v in visits if v > 0):
        u, o = visits[-x], visits[x]
        s = signs[x-1]
        a, b = o or len(word), o+1
        rows.append((s, u or len(word), a if s > 0 else b, u+1, b if s > 0 else a))
    result = tuple(rows)
    inspect(result, int(not word))
    return result


def _faces(pd):
    """Walk around disks, yielding edge labels as positions in the word."""
    succ = {}
    for s, a, b, c, d in pd:
        # At a vertex, positive darts leave and negative darts enter.
        darts = (-a, -s*b, c, s*d)
        for x, y in zip(darts, darts[1:] + darts[:1]):
            succ[-x] = y
    while succ:
        x = next(iter(succ))
        face = []
        while x in succ:
            face.append(abs(x) - 1)
            x = succ.pop(x)
        yield face


def _moves(word, signs):
    for face in _faces(_diagram(word, signs)):
        order = len(face)
        if order > 3:
            continue
        pairs = [(i, (i+1) % len(word)) for i in face]
        labels = tuple(sorted({abs(word[i]) for edge in pairs for i in edge}))
        if len(labels) != order:
            continue  # Local moves require a simple polygon.
        flat = sum(word[i]*word[j] > 0 for i, j in pairs)
        if order == 1 or (order == 2 and flat == 2):
            if order == 2:
                require(sum(signs[x-1] for x in labels) == 0, "type II signs")
            yield labels, tuple(x for x in word if abs(x) not in labels)
        elif order == 3 and flat == 2:
            # Swap the visit order on each of the three strands.
            result = list(word)
            for i, j in pairs:
                result[i], result[j] = result[j], result[i]
            yield labels, tuple(result)


def _step(word, signs, labels):
    results = {v for face, v in _moves(word, signs) if face == labels}
    require(len(results) == 1, "illegal or ambiguous Reidemeister step")
    return results.pop()


def _locked(word, signs):
    n = len(signs)
    require(set(word) == set(range(1, n+1)) | set(range(-n, 0)), "Gauss labels")
    original = _step(word, signs, (n-1, n))
    require(not list(_moves(original, signs)), "available non-increasing move")
    return original


def hard_cases():
    """Initial signed PDs for the locked unknot certificates."""
    return {name: _diagram(_locked(w, s), s) for name, (w, s, _) in _PROOFS.items()}


def traces():
    """Replay the proofs, including the first type II increase and final circle."""
    result = {}
    for name, (word, signs, proof) in _PROOFS.items():
        original = _locked(word, signs)
        stages = [_diagram(original, signs), _diagram(word, signs)]
        for move in proof:
            word = _step(word, signs, move)
            stages.append(_diagram(word, signs))
        require(not word, "incomplete unknotting sequence")
        result[name] = stages
    return result


def verify_moves():
    """Verify all locked starts and paths to the circle."""
    require(len(traces()) == 16, "hard unknot count")


def proof(name):
    """Encode insertion positions, handedness, order and move masks for C."""
    w, signs, path = _PROOFS[name]
    positions = [i for i, x in enumerate(w) if abs(x) > len(signs)-2]
    a, b, c, d = positions
    require(b == a+1 and d == c+1 and abs(w[a]) == len(signs)-1, "insertion")
    return [a, c, signs[-2], int(w[a] > 0), int(w[c] == -w[b]),
            *(sum(1 << (k-1) for k in step) for step in path)]
