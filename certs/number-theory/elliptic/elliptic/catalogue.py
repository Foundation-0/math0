"""Canonical, ordered ASCII transcript. No numeric field comes from the reader."""

from . import cm, descent, finite, models, mordell, tate


SECTIONS = (models, cm, finite, tate, mordell, descent)


def transcript():
    return "".join(row + "\n" for module in SECTIONS for row in module.rows()).encode("ascii")


def matches(path, expected):
    try:
        with path.open("rb") as stream:
            return stream.read(len(expected)+1) == expected
    except OSError:
        return False
