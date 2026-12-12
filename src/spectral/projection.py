"""Serialize bounded witnesses for the stand-alone C checker. No arithmetic."""

_KINDS = ("strict", "weak", "singular", "violation")
_SCHEMES = ("ftcs1", "ftcs2", "upwind", "lf", "leapfrog")


def _flatten(items):
    for item in items:
        if type(item) is list:
            yield from _flatten(item)
        else:
            yield str(item)


def project(record):
    """One newline-terminated proof, or None for a binary64 contrast."""
    name = record["id"]
    if name.startswith("space-"):
        fields = ["S", len(record["matrix"]), _KINDS.index(record["maximum"]) + 1,
                  record["matrix"], record["rows"], record.get("pivots", []),
                  record["inverse"]]
    elif name in ("time-cayley", "time-forged"):
        fields = ["C", len(record["h"]), int(record["unitary"]), record["dt"],
                  record["h"], record["u"], record["gram"]]
    elif name.startswith(("time-verlet-", "time-euler")):
        fields = ["M", len(record["stiffness"]), int(name == "time-euler"),
                  record["step"], record["stiffness"], record["map"], record["metric"]]
    elif name.startswith("time-"):
        fields = ["T", _SCHEMES.index(record["scheme"]) + 1, record["ratio"],
                  int(record["stable"]), record["gap"], record["weights"]]
    elif name.startswith("fourier-"):
        fields = ["F", record["cutoff"], record["dt"], int(record["stable"]),
                  record["explicit"], record["cn"]]
    elif name.startswith("drift-"):
        return None
    else:
        raise ValueError("unsupported projection")
    return (" ".join(_flatten(fields)) + "\n").encode("ascii")
