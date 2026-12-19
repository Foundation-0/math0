"""Find and recheck simplifications with the least possible peak height."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from knotcert.diagram import inspect, require
from knotcert.hard import _moves, _step, hard_cases


def find_path(pd):
    """Try every kink, then depth-first search with no further increases."""
    n = len(pd)
    word, = inspect(pd)["gauss"]
    require(not list(_moves(word, tuple(r[0] for r in pd))), "unlocked start")
    seen = set()

    def down(w, signs):
        if not w:
            return []
        if (w, signs) in seen:
            return None
        seen.add((w, signs))
        choices = list(_moves(w, signs))
        for labels, next_word in choices:
            if any(face == labels and v != next_word for face, v in choices):
                continue
            suffix = down(next_word, signs)
            if suffix is not None:
                return [labels] + suffix
        return None

    for i in range(len(word)):
        for x in (n+1, -n-1):
            expanded = word[:i] + (x, -x) + word[i:]
            for sign in (1, -1):
                signs = tuple(r[0] for r in pd) + (sign,)
                path = down(expanded, signs)
                if path is not None:
                    require(_step(expanded, signs, (n+1,)) == word, "kink")
                    for move in path:
                        expanded = _step(expanded, signs, move)
                    require(not expanded, "unfinished path")
                    return [(i, x, sign)] + path
    raise ValueError("no height-one path found")


if __name__ == "__main__":
    for name, diagram in hard_cases().items():
        print(name, len(diagram)+1, *find_path(diagram))
