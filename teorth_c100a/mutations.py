"""Each altered input must fail the specified mathematical or structural check."""
from pathlib import Path
from runpy import run_path
import sys

oracle = run_path(str(Path(__file__).with_name("second.py")))
c = oracle["read"](sys.argv[1])
oracle["prepare"](c)
p = c["probes"][0]
t = c["transfers"][-1]
a = c["aux_ineqs"][0]
e = c["exact_totals"]
killed = 0


def change(name, obj, key, replacement, reason, check="prepare"):
    global killed
    old = obj[key]
    obj[key] = replacement
    try:
        oracle[check](c)
    except ValueError as exc:
        if str(exc) != reason:
            raise
        print(f"Rejected {name} ({reason})")
        killed += 1
    else:
        raise RuntimeError(f"undetected mutation {name}")
    finally:
        obj[key] = old


change("repeated point", p["coords"], 1, p["coords"][0], "coincident probe points")
change("changed radical", p["coords"][0], 1, 1, "incongruent ordered transfer")
change("missing transfer", c, "transfers", c["transfers"][:-1], "wrong transfer count")
change("unbalanced orbit", t, "w_v", 2, "unbalanced transfer")
change("reversed copy", t["v_list"], 0, t["v_list"][0][::-1], "incongruent ordered transfer")
change("duplicate site", t["u_list"][0], 1, 0, "bad transfer vertices")
change("negative vertex", t["v_list"][1], 3, -1, "bad transfer index")
change("duplicate pattern", t, "entries", t["entries"]*2, "repeated transfer index")
change("overflowing pattern", t["entries"][0], 0, 4096, "invalid pattern index")
change("negative multiplier", a, "lam", -1, "bad hypermetric parameters")
change("unbalanced signs", a["b_vec"], 0, -1, "bad hypermetric parameters")
change("zero spacing", a["pts"], 0, a["pts"][1], "coincident auxiliary points")
change("changed triangle radius", c["aux_ineqs"][-1], "r2", 42, "unknown squared radius")
change("forbidden triangle", e["argmax_masks"], 0, 2**36-1, "forbidden triangle")
change("smaller maximum", e["B_per_probe"], 0, e["B_per_probe"][0]-1, "witness score mismatch")
change("radial coefficient", c["bessel_weights"], 0, 1, "wrong radial coefficients")
change("unknown radius", c["bessel_radii"], 0, ["rat", 111, 1], "unknown squared radius")
change("singleton total", e, "K", e["K"]+1, "wrong totals")
change("constant mode", e, "G", e["G"]+1, "wrong totals")
change("premature tail", e, "T0", 4096, "tail below floor", "spectral")
change("floor above zero mode", e, "A", e["G"]+1, "endpoint below floor", "spectral")
change("round down", c, "bound_num", c["bound_num"]-1, "insufficient margin")
# A legal, correctly scored witness is insufficient to prove a maximum.
probes, triangles, tables, maxima, _ = oracle["prepare"](c)
mask = e["argmax_masks"][2]
mask -= mask & -mask
score = sum(values[sum(((mask >> i) & 1) << j for j, i in enumerate(vs))]
            for vs, values in tables[2])
if score >= maxima[2]:
    raise RuntimeError("expected a suboptimal witness")
altered = dict(e, argmax_masks=e["argmax_masks"][:2]+[mask],
               B_per_probe=maxima[:2]+[score], B=e["B"]-maxima[2]+score)
change("suboptimal admissible witness", c, "exact_totals", altered,
       "incorrect maximum", "finite")
print(killed, "mutations rejected")
