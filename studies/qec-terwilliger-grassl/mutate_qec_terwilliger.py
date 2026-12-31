"""Deterministic adversarial replay. No writes in the input directory."""

import sys
import json
import hashlib
import shutil
import tempfile
from pathlib import Path
from collections import Counter
from copy import deepcopy

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import verify_qec_terwilliger as left
import independent_recheck as right


def main():
    index = left.decode((ROOT.joinpath("manifest.json")).read_bytes())
    left.require(
        left.digest(left.canonical(index)) == left.PIN == right.PIN, "trust roots"
    )
    pool = {}
    for entry in index["records"]:
        m = entry["meta"]
        data = (ROOT.joinpath("certificates", m["id"] + ".json")).read_bytes()
        left.require(left.digest(data) == entry["sha256"], "invalid source")
        pool.setdefault(m["kind"], []).append((m, left.decode(data)))
    counts = Counter()
    defects = []
    dig = hashlib.sha256()

    def test(category, name, raw, functions):
        counts[category] += 1
        dig.update(left.canonical([category, name, left.digest(raw)]))
        for label, fn in zip(("primary", "independent"), functions):
            try:
                fn()
            except ValueError:
                continue
            except Exception as error:
                defects.append([category, name, label, "crash", type(error).__name__])
            else:
                defects.append([category, name, label, "survived"])

    def change(category, pair, path, value, meta=None):
        m, c = pair
        z = deepcopy(c)
        slot = z
        for segment in path[:-1]:
            slot = slot[segment]
        if value is None:
            del slot[path[-1]]
        else:
            slot[path[-1]] = value
        raw = left.canonical(z)
        target = m if meta is None else meta
        test(
            category,
            m["id"] + str(path),
            raw,
            (
                lambda: left.check(left.decode(raw), target),
                lambda: right.verify_one(right.parse(raw), target),
            ),
        )

    # Controls for the unpinned mathematical interfaces.
    for rows in pool.values():
        m, c = rows[0]
        left.require(
            left.check(c, m) == right.verify_one(c, m), "missing positive control"
        )
    for pair in (
        pool["witness"][:5] + pool["sdp"][-4:] + pool["lp"][:4] + pool["css"][:3]
    ):
        m, c = pair
        for field, v in [
            (
                "scope",
                "general_quantum" if m["scope"] != "general_quantum" else "stabilizer",
            ),
            ("k", 99),
            ("n", m["n"] + 1),
            ("K", m["K"] + 1),
            ("d", m["d"] + 1),
            ("D", 3),
            ("statement", m["statement"] + "!"),
            ("novelty", "N2_provisional"),
            ("extra", 1),
            ("id", None),
        ]:
            change("binding", pair, [field], v)
    for pair in pool["lp"][:48]:
        m, c = pair
        change("MacWilliams", pair, ["proof", "dual", "D0"], -(10**70))
        change("LP primal", pair, ["proof", "below", 0], c["proof"]["below"][0] + 1)
    for pair in pool["lp"]:
        for row in pair[1]["proof"]["dual"]:
            if row.startswith("H"):
                change("shadow", pair, ["proof", "dual", row], 10**70)
                break
    for pair in pool["ame2"] + pool["ame3"] + pool["ame4"]:
        change("swap", pair, ["proof", "minus"], 0)
    for pair in pool["css"][::3]:
        change("CSS split", pair, ["proof", 0], None)
    for pair in pool["impurity"]:
        change("integrality", pair, ["proof", "I"], -1)
    for pair in pool["witness"][:24]:
        m, c = pair
        L = c["proof"]["rows"]
        n = m["n"]
        change("rank", pair, ["proof", "rows", 1], L[0])
        s = next(i for i, x in enumerate(L[1]) if x == "1")
        j = s + n + 1 if s < n else s - n - 1
        flip = L[0][:j] + str(1 - int(L[0][j])) + L[0][j + 1 :]
        change("commutation", pair, ["proof", "rows", 0], flip)
        # Even if an untrusted issuer regenerates a stronger statement, recompute d.
        target = left.describe(n, m["K"], m["d"] + 1, m["scope"], m["kind"], m["mode"])
        fake = target | {"proof": c["proof"]}
        raw = left.canonical(fake)
        test(
            "distance",
            m["id"],
            raw,
            (
                lambda: left.check(left.decode(raw), target),
                lambda: right.verify_one(right.parse(raw), target),
            ),
        )
    pair = pool["sdp"][0]
    p = ["proof", "dual", "psd"]
    for key, B in pair[1]["proof"]["dual"]["psd"].items():
        change("PSD pivot", pair, p + [key, 0, 0], -1)
        if len(B) > 1:
            change("symmetry", pair, p + [key, 0, 1], B[0][1] + 1)
    for key, B in list(pair[1]["proof"]["dual"]["psd"].items())[:8]:
        change("block omitted", pair, p + [key], None)
        change("Terwilliger residual", pair, p + [key, 0, 0], B[0][0] + 10**100)
    for name in pair[1]["proof"]["dual"]["linear"]:
        if name.startswith("R"):
            change("moment equation", pair, ["proof", "dual", "linear", name], 10**80)
    split = pool["split"][0]
    for name in [k for k in split[1]["proof"]["dual"]["linear"] if k.startswith("F")][
        :5
    ]:
        change("Fourier equation", split, ["proof", "dual", "linear", name], 10**80)
    for rec in pool["box"]:
        change(
            "integer inverse",
            rec,
            ["proof", "inverse", 0, 0],
            rec[1]["proof"]["inverse"][0][0] + 1,
        )
        change(
            "envelope",
            rec,
            ["proof", "bounds", next(iter(rec[1]["proof"]["bounds"]))],
            {},
        )
    for rec in pool["box"]:
        if rec[0]["n"] == 16:
            change("conditional transform", rec, ["proof", "refutations", 0], {})
    for bad in [
        b'{"x":1,"x":1}\n',
        b'{"a":NaN}\n',
        b"[Infinity]\n",
        b"[-Infinity]\n",
        b"1.0\n",
        b"[true]\n",
        b'{"x":false}\n',
        b"null\n",
        b'"\xff"\n',
        b"{}",
        b'{"d":2, "n":3}\n',
        b'{"n":1,"a":2}\n',
        b"{}\n\n",
        b"[0,]\n",
        b"0\n1\n",
        b"[" * 40 + b"0" + b"]" * 40 + b"\n",
        b"[" * 12000 + b"0" + b"]" * 12000 + b"\n",
        b'{"a":' * 6000 + b"{}" + b"}" * 6000 + b"\n",
    ]:
        test(
            "JSON",
            str(len(bad)),
            bad,
            (lambda: left.decode(bad), lambda: right.parse(bad)),
        )
    with tempfile.TemporaryDirectory() as temp:
        base = Path(temp)
        samples = base.joinpath("certificates")
        samples.mkdir()
        for source in ROOT.joinpath("certificates").iterdir():
            shutil.copyfile(source, samples.joinpath(source.name))
        for f in left.AUX | {"SHA256SUMS"}:
            shutil.copyfile(ROOT.joinpath(f), base.joinpath(f))

        def run_file(f, payload, operation=None):
            file = base.joinpath(f)
            orig = file.read_bytes() if file.is_file() else None
            if payload is None:
                file.unlink()
            else:
                file.write_bytes(payload)
            test(
                "file set",
                f,
                # Hash the edit rule for checksums to avoid a self-reference
                # through R4.json. The actual changed bytes are tested above.
                operation.encode() if operation else (payload or b""),
                (lambda: left.release(base), lambda: right.audit(base)),
            )
            if orig is None:
                file.unlink()
            else:
                file.write_bytes(orig)

        run_file("manifest.json", left.canonical(dict(index, grassl="0" * 64)))
        run_file("manifest.json", b"[" * 10000 + b"0" + b"]" * 10000 + b"\n")
        run_file(
            "manifest.json", left.canonical(dict(index, records=index["records"][1:]))
        )
        text = (base.joinpath("SHA256SUMS")).read_bytes()
        for label, fragment in zip(
            ("truncated", "extra line", "wrong separator", "empty"),
            (text[2:], text + b"bad\n", text.replace(b"  ", b" ", 1), b""),
        ):
            run_file("SHA256SUMS", fragment, label)
        run_file("grassl.json", b"{}\n")
        run_file("certificates/extra.json", b"{}\n")
        first = "certificates/" + index["records"][0]["meta"]["id"] + ".json"
        run_file(first, None)
        run_file(first, b"{}\n")
        fake = left.canonical(dict(index["records"][0]["meta"], proof={}))
        (base.joinpath(first)).write_bytes(fake)
        run_file(
            "SHA256SUMS",
            text.replace(
                index["records"][0]["sha256"].encode(), left.digest(fake).encode()
            ),
            "resigned forged proof",
        )
    total = sum(counts.values())
    print(
        json.dumps(
            dict(
                cases=total,
                checks=2 * total,
                by_family=dict(counts),
                errors=defects,
                killed=total if not defects else "incomplete",
                crashed=sum(t[3] == "crash" for t in defects),
                survivors=sum(t[3] == "survived" for t in defects),
                suite=dig.hexdigest(),
            ),
            sort_keys=True,
            separators=(",", ":"),
        )
    )
    return int(bool(defects) or total < 300)


if __name__ == "__main__":
    sys.exit(main())
